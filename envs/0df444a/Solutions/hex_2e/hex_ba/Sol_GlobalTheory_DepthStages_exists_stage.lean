-- Prove2me | solution 1 for GlobalTheory.DepthStages.exists_stage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:58:12.840861+00:00
-- url     : https://prove2.me/submissions/a79a8061-57d5-4f08-b965-ca4880519692

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_5c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAImports
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBasesStatement
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootExtractionLemmaSheafStatement
import Definitions.hex_2b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedBlocksMulInvIntegralUnitDetStatement
import Definitions.hex_35.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootTrickFinsetCurvesBlockInverseStatement
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RebasedTypicalCurvesIsBasisStatement
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTangentOfTypeStatement
import Definitions.hex_8a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowA
import Theorems.hex_1f.hex_be.Thm_GlobalTheory_DepthStages_glue_ne_zero
import Theorems.hex_d2.hex_39.Thm_GlobalTheory_DepthStages_finrank_mod_le
import Theorems.hex_ca.hex_f1.Thm_GlobalTheory_T_glued_blocks_mul_inv_integral_unit_det
import Theorems.hex_e2.hex_bf.Thm_GlobalTheory_T_rebased_typical_curves_isBasis
import Theorems.hex_2a.hex_a8.Thm_GlobalTheory_T_root_extraction_lemma_sheaf
import Theorems.hex_72.hex_62.Thm_GlobalTheory_T_root_trick_finset_curves_block_inverse
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open GlobalTheory GlobalTheory.DepthStages
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.DepthStages
theorem _root_.solution [IsAlgClosed C] [CharZero C] {p : ℕ} (hp : p.Prime) (hv : v (p : C) = 1)
    {h : ℕ} {ty : Fin d → ZMod h} {G : LogFGL v d} {γ : Fin d → Fin d → PowerSeries C}
    (hB : IsBasis G p ty γ) (S : ZMod h → Finset (Fin d)) (hS : ∀ i a, a ∈ S i → ty a = i)
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (W : ZMod h → Submodule C (Fin d → C))
    (hW : ∀ i, ∃ t : Finset (Fin d → C), t.card ≤ j ∧
      ∀ a ∈ S i, G.lc p (γ a) n ∈ W i ⊔ Submodule.span C (t : Set (Fin d → C))) :
    ∃ (γ' : Fin d → Fin d → PowerSeries C) (D : ZMod h → Finset (Fin d)), IsBasis G p ty γ' ∧
      (∀ i, (D i).card ≤ j) ∧
      (∀ a m (U : Submodule C (Fin d → C)),
        (∀ b, (b = a ∨ (a ∈ S (ty a) ∧ b ∈ S (ty a))) → G.lc p (γ b) m ∈ U) →
          G.lc p (γ' a) m ∈ U) ∧
      (∀ a (U : Submodule C (Fin d → C)),
        (∀ b, (b = a ∨ (a ∈ S (ty a) ∧ b ∈ S (ty a))) → tangent (γ' b) ∈ U) →
          tangent (γ a) ∈ U) ∧
      ∀ a ∈ S (ty a), a ∉ D (ty a) → G.lc p (γ' a) n ∈ W (ty a) := by
  have key := fun i => GlobalTheory.T.root_trick_finset_curves_block_inverse GlobalTheory.T.root_extraction_lemma_sheaf C v p hp hv d h ty i G γ (S i) (fun a _ => hB.1 a)
    (fun a ha => hS i a ha ▸ hB.2.1 a) n j hn ((Fin d → C) ⧸ W i) (W i).mkQ (by
      obtain ⟨t, ht, hta⟩ := hW i
      have := finrank_mod_le (W i) t ((fun a => G.lc p (γ a) n) '' (S i : Set (Fin d)))
        (by rintro _ ⟨a, ha, rfl⟩; exact hta a ha)
      rw [Set.image_image] at this
      exact this.trans ht)
  choose x y D hDS hDj hxi hyi hxs hys hxy hLa using key
  obtain ⟨hXi, hXY, hXd⟩ := GlobalTheory.T.glued_blocks_mul_inv_integral_unit_det C v d (ZMod h) ty S x y hS hxs hys hxi hyi hxy
  obtain ⟨hB', htan, hlc⟩ := GlobalTheory.T.rebased_typical_curves_isBasis C v p hp hv d h ty G γ (glue ty S x) hB hXi hXd (by
    intro a b hab
    rcases glue_ne_zero hxs hab with rfl | ⟨-, hb⟩
    · rfl
    · exact hS _ _ hb)
  refine ⟨_, D, hB', hDj, fun a m U hU => ?_, fun a U hU => ?_, fun a ha haD => ?_⟩
  · rw [hlc]
    refine U.sum_mem fun b _ => ?_
    by_cases hab : glue ty S x a b = 0
    · rw [hab, zero_pow (pow_ne_zero _ hp.ne_zero), zero_smul]; exact U.zero_mem
    · exact U.smul_mem _ (hU b (glue_ne_zero hxs hab))
  · have hYX : glue ty S y * glue ty S x = 1 := mul_eq_one_comm.1 hXY
    have e : tangent (γ a) = ∑ b, glue ty S y a b • tangent (rebase G (glue ty S x) γ b) := by
      simp only [htan, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, hYX, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [e]
    refine U.sum_mem fun b _ => ?_
    by_cases hab : glue ty S y a b = 0
    · rw [hab, zero_smul]; exact U.zero_mem
    · exact U.smul_mem _ (hU b (glue_ne_zero hys hab))
  · have := hLa (ty a) a ha haD
    rw [hlc]
    simp only [glue, Matrix.of_apply, if_pos ha]
    exact (Submodule.Quotient.mk_eq_zero _).1 this
end GlobalTheory.DepthStages
