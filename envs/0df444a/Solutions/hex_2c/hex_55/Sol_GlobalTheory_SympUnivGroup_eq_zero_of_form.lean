-- Prove2me | solution 1 for GlobalTheory.SympUnivGroup.eq_zero_of_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:22.119747+00:00
-- url     : https://prove2.me/submissions/bacda8ed-1ca0-4f58-a58f-119874bdfd0e

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.SympUnivGroup
variable {g : ℕ}
namespace GlobalTheory.SympUnivGroup
theorem _root_.solution {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) {v : Fin g → ℂ}
    (h : star v ⬝ᵥ (cx Y *ᵥ v) = 0) : v = 0 := by
  set x : Fin g → ℝ := fun i => (v i).re
  set y : Fin g → ℝ := fun i => (v i).im
  have hre : (star v ⬝ᵥ (cx Y *ᵥ v)).re = x ⬝ᵥ (Y *ᵥ x) + y ⬝ᵥ (Y *ᵥ y) := by
    simp only [dotProduct, mulVec, cx, Matrix.map_apply, Pi.star_apply, Complex.re_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, x, y]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im] <;> ring
  rw [h, Complex.zero_re] at hre
  have hx := hY.posSemidef.dotProduct_mulVec_nonneg x
  have hy := hY.posSemidef.dotProduct_mulVec_nonneg y
  simp only [star_trivial] at hx hy
  have hx0 : x = 0 := by
    by_contra hne
    have := hY.dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    linarith
  have hy0 : y = 0 := by
    by_contra hne
    have := hY.dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    linarith
  funext i
  apply Complex.ext
  · exact congrFun hx0 i
  · exact congrFun hy0 i
end GlobalTheory.SympUnivGroup
