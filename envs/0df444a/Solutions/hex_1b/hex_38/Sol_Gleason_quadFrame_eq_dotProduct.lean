-- Prove2me | solution 1 for Gleason.quadFrame_eq_dotProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:24.061903+00:00
-- url     : https://prove2.me/submissions/93b19924-afc0-4ac3-822f-384e7081c67f

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_32.hex_a4.Thm_Gleason_real_inner_eq_dotProduct
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {M α m W : ℝ}
include F
omit F
namespace Gleason
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) :
    quadFrame M α m p q r s = ⇑s ⬝ᵥ ((M • vecMulVec (⇑p) (⇑p) + α • vecMulVec (⇑q) (⇑q)
      + m • vecMulVec (⇑r) (⇑r)) *ᵥ ⇑s) := by
  simp only [quadFrame, real_inner_eq_dotProduct, dotProduct, Matrix.mulVec, Matrix.add_apply,
    Matrix.smul_apply, vecMulVec_apply, Fin.sum_univ_three, smul_eq_mul]
  ring
end Gleason
