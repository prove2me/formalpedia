-- Prove2me | solution 1 for UpperTheory.Lit.Bur.KShift.weight_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:17.225569+00:00
-- url     : https://prove2.me/submissions/9bfa19a2-1d06-4af9-b034-656fcfd0679a

import Mathlib
import Definitions.hex_17.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_NsqEqRnSq
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_08.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_WeightsCompactStabilizer
import Definitions.hex_63.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_KShift
import Theorems.hex_3c.hex_20.Thm_UpperTheory_Lit_Bur_KShift_lowSpan_le_ann
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_68.hex_de.Thm_GlobalTheory_CompanionTheory_DSHighestOfKType_isWeight_apply
import Theorems.hex_bb.hex_1e.Thm_GlobalTheory_CompanionTheory_KLowSpan_inner_eq_zero_of_weight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil



set_option autoImplicit false
open scoped InnerProductSpace
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open CompanionTheory.D.gk.HwAlg (word word_nil word_cons)
open GlobalTheory.CompanionTheory.KLowSpan (kLowSpan KLower)
open PI.UpqRep (root)
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.KShift
variable {n : ℕ} {ε : Fin n → Bool}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {E : Fin n → Fin n → Module.End ℂ V}
namespace UpperTheory.Lit.Bur.KShift
theorem _root_.solution (hE : GlRel E) (hU : KUnit ε E) {μ μ' : Fin n → ℝ} {v x : V}
    (hv : IsWeight E μ v) (hx : KHighest ε E μ' x) (hx0 : x ≠ 0)
    (hxT : x ∈ nbr E (kLowSpan ε E v)) : μ' = μ ∨ ∃ a b, μ' = μ + root a b := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hv' : v ∈ annSub E x :=
    ⟨GlobalTheory.CompanionTheory.KLowSpan.inner_eq_zero_of_weight hU hx.1 hv h1, fun a b =>
      GlobalTheory.CompanionTheory.KLowSpan.inner_eq_zero_of_weight hU hx.1
        (GlobalTheory.CompanionTheory.DSHighestOfKType.isWeight_apply hE hv a b) (h2 a b)⟩
  have hann := lowSpan_le_ann hE hU hx hv'
  have hle : nbr E (kLowSpan ε E v) ≤ (ℂ ∙ x)ᗮ := by
    refine sup_le (fun s hs => ?_) (iSup_le fun p => ?_)
    · exact (Submodule.mem_orthogonal_singleton_iff_inner_right).2 (hann hs).1
    · rintro _ ⟨s, hs, rfl⟩
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right).2 ((hann hs).2 p.1 p.2)
  exact hx0 (inner_self_eq_zero.1 ((Submodule.mem_orthogonal_singleton_iff_inner_right).1 (hle hxT)))
end UpperTheory.Lit.Bur.KShift
