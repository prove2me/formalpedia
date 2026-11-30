-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_exists_smul_of_projPt_eq_81c1b614f963
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:24:05.365187+00:00
-- url     : https://prove2.me/submissions/c3471529-0ced-45f2-9b21-948540d5dd26

import Mathlib
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
import Theorems.hex_02.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_blockNormSq_pos_bbb08cf0584e
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set ComplexConjugate Manifold
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingWeight
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingWeight
theorem _root_.solution {z w : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0)
    (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) (h : projPt z = projPt w) :
    ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ w = fun p => c p.1 * z p := by
  have hNz : ∀ k, (blockNormSq z k : ℂ) ≠ 0 := fun k =>
    Complex.ofReal_ne_zero.2 (blockNormSq_pos hz k).ne'
  have hNw : ∀ k, (blockNormSq w k : ℂ) ≠ 0 := fun k =>
    Complex.ofReal_ne_zero.2 (blockNormSq_pos hw k).ne'
  choose j hj using hz
  have hrel : ∀ k i, z ⟨k, i⟩ * conj (z ⟨k, j k⟩) / (blockNormSq z k : ℂ) =
      w ⟨k, i⟩ * conj (w ⟨k, j k⟩) / (blockNormSq w k : ℂ) := fun k i => congrFun h ⟨k, (i, j k)⟩
  have hwj : ∀ k, w ⟨k, j k⟩ ≠ 0 := by
    intro k hk
    have e := hrel k (j k)
    rw [hk, map_zero, mul_zero, zero_div, div_eq_zero_iff] at e
    rcases e with e | e
    · exact hj k (mul_self_eq_zero.1 (by simpa [Complex.mul_conj] using e))
    · exact hNz k e
  refine ⟨fun k => conj (z ⟨k, j k⟩) * (blockNormSq w k : ℂ) /
    ((blockNormSq z k : ℂ) * conj (w ⟨k, j k⟩)), fun k => ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero ((map_ne_zero _).2 (hj k)) (hNw k))
      (mul_ne_zero (hNz k) ((map_ne_zero _).2 (hwj k)))
  · funext p
    obtain ⟨k, i⟩ := p
    have e := hrel k i
    have hcw : conj (w ⟨k, j k⟩) ≠ 0 := (map_ne_zero _).2 (hwj k)
    rw [div_eq_div_iff (hNz k) (hNw k)] at e
    show w ⟨k, i⟩ = _ * z ⟨k, i⟩
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (hNz k) hcw)]
    linear_combination -e
end GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingWeight
