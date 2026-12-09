-- Prove2me | solution 1 for GlobalTheory.CuspDescent.flow_shrink
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:03:00.649076+00:00
-- url     : https://prove2.me/submissions/707d5360-ffa0-47da-8218-25968ac4f383

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_89.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicThreshold
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_02.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModerateGrowthOfFirstMinimumAndFlowBounds
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_8d.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_maj_pos
import Theorems.hex_4e.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_emb
import Theorems.hex_0d.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_FD_IsotropicThreshold_c_pos
import Theorems.hex_9d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_c_pos
import Theorems.hex_1b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_c_pos
import Theorems.hex_20.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_TwoSidedBoostBounds_c_pos
import Theorems.hex_02.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_FD_emb_ne_zero
import Theorems.hex_64.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_FD_flowDomainCriterion_holds
import Theorems.hex_16.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspDescent
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.CuspDescent
theorem _root_.solution {ξ : Fin r → E} (hξ : X.IsIso ξ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) {q : ℝ} (hq : 0 < q)
    (s : X.Ψ → ℝ) :
    X.flow ξ (fun τ => (s τ : ℂ) + I * (((q - 1) * X.tt ξ x τ : ℝ) : ℂ)) x ∈ X.dom ∧
    ∀ τ, X.maj (X.flow ξ (fun τ => (s τ : ℂ) + I * (((q - 1) * X.tt ξ x τ : ℝ) : ℂ)) x) τ (Data.emb τ.1 ξ) =
      q⁻¹ * X.maj x τ (Data.emb τ.1 ξ) := by
  have hiso : X.IsIsoV (fun τ => Data.emb τ.1 ξ) := fun τ =>
    ⟨by rw [hermC_emb, hξ.2.1, map_zero], emb_ne_zero τ.1 hξ.2.2⟩
  obtain ⟨h1, h2⟩ := flowDomainCriterion_holds r X _ hiso x hx (fun τ => (s τ : ℂ) + I * (((q - 1) * X.tt ξ x τ : ℝ) : ℂ))
  have him : ∀ τ, ((s τ : ℂ) + I * (((q - 1) * X.tt ξ x τ : ℝ) : ℂ)).im = (q - 1) * X.tt ξ x τ := by
    intro τ
    rw [add_im, ofReal_im, I_mul_im, ofReal_re, zero_add]
  have hm : ∀ τ, 0 < X.maj x τ (Data.emb τ.1 ξ) := fun τ => X.maj_pos hx τ (hiso τ).2
  have ht : ∀ τ, 0 < X.tt ξ x τ := fun τ => one_div_pos.mpr (mul_pos (IsotropicThreshold.c_pos X τ) (hm τ))
  have hd := h1.mpr fun τ => by
    rw [him]
    show 0 < 1 + (q - 1) * X.tt ξ x τ / X.tt ξ x τ
    rw [mul_div_assoc, div_self (ht τ).ne']
    linarith
  refine ⟨hd, fun τ => ?_⟩
  have h3 := h2 hd τ
  rw [him] at h3
  have h4 := X.maj_pos hd τ (hiso τ).2
  have h5 := IsotropicThreshold.c_pos X τ
  have h6 := hm τ
  change 1 / (X.c τ * X.maj (X.flow ξ _ x) τ (Data.emb τ.1 ξ)) = 1 / (X.c τ * X.maj x τ (Data.emb τ.1 ξ)) +
    (q - 1) * (1 / (X.c τ * X.maj x τ (Data.emb τ.1 ξ))) at h3
  change 0 < X.maj (X.flow ξ _ x) τ (Data.emb τ.1 ξ) at h4
  generalize X.maj (X.flow ξ _ x) τ (Data.emb τ.1 ξ) = a at h3 h4 ⊢
  field_simp at h3 ⊢
  linarith
end GlobalTheory.CuspDescent
