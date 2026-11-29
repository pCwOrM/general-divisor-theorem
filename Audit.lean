import GDTMain
import VolkanBridge

-- Core GDT headline theorems (GDTMain, DensityLimit, CorrectionBridge, DensityBridge, GeneralDivisorTheorem)
#print axioms GeneralDivisorTheorem.general_divisor_theorem
#print axioms GeneralDivisorTheorem.density_limit
#print axioms GeneralDivisorTheorem.density_error_bound
#print axioms GeneralDivisorTheorem.density_rate_error_bound
#print axioms GeneralDivisorTheorem.gdt_correction_identity
#print axioms GeneralDivisorTheorem.gdt_count_per_period
#print axioms GeneralDivisorTheorem.countBelow_div_mod
#print axioms GeneralDivisorTheorem.coprime_m_R

-- Bidirectional specification equivalence bridge (VolkanBridge: Functional API <-> Prime-Support Set Spec)
#print axioms VolkanBridge.d_param_agrees
#print axioms VolkanBridge.R_param_agrees
#print axioms VolkanBridge.T_min_agrees
#print axioms VolkanBridge.C_factor_agrees
#print axioms VolkanBridge.S_indicator_agrees
#print axioms VolkanBridge.bridge_inadmissible_empty
#print axioms VolkanBridge.bridge_periodic
#print axioms VolkanBridge.benchmark_N18_m2_agreement
#print axioms VolkanBridge.benchmark_N5_m6_agreement
#print axioms VolkanBridge.benchmark_canonical_C_factors
