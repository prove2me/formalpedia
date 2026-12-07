-- Prove2me | solution 2 for BSLambda.Numerics.D21_eq_thirtysix_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:29:42.332484+00:00
-- url     : https://prove2.me/submissions/cf6a1a7e-e4c4-44bc-bf05-0ca2109852c5

module
public import Definitions.hex_e0.hex_50.Def_LeanPool_BlockSpectralSensitivity_Numerics_Binomial
public import Definitions.hex_ae.hex_69.Def_LeanPool_BlockSpectralSensitivity_Numerics_Logs
public import Definitions.hex_99.hex_65.Def_LeanPool_BlockSpectralSensitivity_Numerics_LLLBounds
set_option autoImplicit true
@[expose] public section
public section
open BSLambda BSLambda.Numerics
theorem solution : D21 = 36 * 214620087510 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
