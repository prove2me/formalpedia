-- Prove2me | solution 1 for GlobalTheory.ThFr.hermForm_Hm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:30:16.591611+00:00
-- url     : https://prove2.me/submissions/8caf39bc-8369-4c58-8e9d-1a1c6cff6b07

import Mathlib
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_PolyDerivSmulLetter
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOfTriangular
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Theorems.hex_8f.hex_33.Thm_GlobalTheory_ThFr_hermForm_Hm_eq_diagonal
import Theorems.hex_1d.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_bOf_mem
import Theorems.hex_9d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_c_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm omegaStd)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r)
variable {bas}
variable (hs : IsSympl X bas) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
include hs hx
namespace GlobalTheory.ThFr
theorem _root_.solution {z : Fin g → ℂ} (hz : z ≠ 0) : 0 < (hermForm (Hm X bas idx x) z z).re := by
  rw [hermForm_Hm_eq_diagonal idx hs hx]
  set y := (borMat X (FrameDegreeData.bOf X x)).submatrix idx idx *ᵥ z with hy
  have hy0 : y ≠ 0 := fun h => det_borMat_ne_zero (FrameDegreeData.bOf_mem X hx) idx
    (Matrix.exists_mulVec_eq_zero_iff.1 ⟨z, hz, h⟩)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hy0
  have h : (hermForm (Matrix.diagonal fun i => (X.c (idx i).1 : ℂ)) y y).re =
      ∑ i, X.c (idx i).1 * normSq (y i) := by
    rw [hermForm, dotProduct, re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, mul_left_comm, Pi.star_apply, RCLike.star_def, mul_conj,
      ← ofReal_mul, ofReal_re]
  rw [h]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (c_pos X _).le (normSq_nonneg _))
    ⟨k, Finset.mem_univ _, mul_pos (c_pos X _) (normSq_pos.2 hk)⟩
end GlobalTheory.ThFr
