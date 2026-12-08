-- Prove2me | solution 3 for BSLambda.Numerics.D21_eq_thirtysix_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:44:38.540956+00:00
-- url     : https://prove2.me/submissions/3d2ba2f6-f7a0-43c9-a586-da789ba19e9a

module
public import Definitions.hex_e0.hex_50.Def_LeanPool_BlockSpectralSensitivity_Numerics_Binomial
public import Definitions.hex_ae.hex_69.Def_LeanPool_BlockSpectralSensitivity_Numerics_Logs
public import Definitions.hex_99.hex_65.Def_LeanPool_BlockSpectralSensitivity_Numerics_LLLBounds
set_option autoImplicit true
@[expose] public section
public section
open BSLambda BSLambda.Numerics
theorem solution : D21 = 36 * 214620087510 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold D21; first | rfl | ring | abel | norm_num | simp_all | grind)
