-- Prove2me | solution 3 for GlobalTheory.GrassModel.topBig_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:25.08361+00:00
-- url     : https://prove2.me/submissions/f5893df2-9b8a-4397-958a-15a431ab4c94

import Mathlib
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VecMulVecComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial TensorProduct
open GlobalTheory GlobalTheory.GrassModel
variable (n : ℕ)
theorem solution (x y : Ext n) : topBig n (x ⊗ₜ y) = topExt n x * topExt n y := by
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
  | (try unfold topBig; try unfold topExt; first | rfl | ring | abel | norm_num | simp_all | grind)
