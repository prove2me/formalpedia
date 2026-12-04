-- Prove2me | solution 1 for GlobalTheory.DepthStages.exists_stageInv_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:37:39.986717+00:00
-- url     : https://prove2.me/submissions/7376930e-bcf9-46fa-83d8-c618f428b02a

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
import Theorems.hex_2e.hex_ba.Thm_GlobalTheory_DepthStages_exists_stage
import Theorems.hex_ad.hex_32.Thm_GlobalTheory_DepthStages_even_val_add_two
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
theorem _root_.solution [IsAlgClosed C] [CharZero C] {p : ℕ} (hp : p.Prime)
    (hv : v (p : C) = 1) {h : ℕ} (h0 : 0 < h) (hh : Even h) {ty : Fin d → ZMod h} {G : LogFGL v d}
    {j K : ℕ} {γ : Fin d → Fin d → PowerSeries C} {dp : Fin d → ℤ}
    (hI : StageInv G p ty j K γ dp) :
    ∃ (γ' : Fin d → Fin d → PowerSeries C) (dp' : Fin d → ℤ), StageInv G p ty j (K + 1) γ' dp' := by
  classical
  obtain ⟨hB, hr, ho, hc, hl⟩ := hI
  have hev : ∀ a, 0 ≤ dp a → Even (ty a).val := fun a ha => by
    by_contra hne
    have := ho a (Nat.not_even_iff_odd.1 hne)
    omega
  obtain ⟨γ', D, hB', hD, hlc, htan, hW⟩ := exists_stage hp hv hB
    (fun i => Finset.univ.filter fun a => ty a = i ∧ dp a = K)
    (fun i a ha => (Finset.mem_filter.1 ha).2.1) (n := 2) (by norm_num) j
    (fun i => Submodule.span C
      (Set.range fun b : {b // ty b = i + 2 ∧ (K : ℤ) ≤ dp b} => tangent (γ b.1))) (by
      intro i
      by_cases hi : Even i.val
      · refine ⟨(Finset.univ.filter fun b => ty b = i + 2 ∧ dp b = K - 1).image
            fun b => tangent (γ b),
          Finset.card_image_le.trans (hc _ (even_val_add_two h0 hh hi) _ (by omega)),
          fun a ha => ?_⟩
        obtain ⟨-, rfl, haK⟩ := Finset.mem_filter.1 ha
        refine Submodule.span_le.2 ?_ (hl a (by omega)).2
        rintro _ ⟨b, rfl⟩
        obtain ⟨b, hb1, hb2⟩ := b
        by_cases hbK : (K : ℤ) ≤ dp b
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨b, hb1, hbK⟩, rfl⟩)
        · refine Submodule.mem_sup_right (Submodule.subset_span ?_)
          simp only [Finset.coe_image]
          exact ⟨b, by simpa using ⟨hb1, by omega⟩, rfl⟩
      · refine ⟨∅, by simp, fun a ha => ?_⟩
        obtain ⟨-, rfl, haK⟩ := Finset.mem_filter.1 ha
        exact absurd (hev a (by omega)) hi)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlc htan hW
  set dp' : Fin d → ℤ := fun a => if dp a = K ∧ a ∉ D (ty a) then K + 1 else dp a with hdp'
  have hge : ∀ a, dp a ≤ dp' a := fun a => by
    simp only [hdp']; split_ifs with hc' <;> omega
  have hspan : ∀ (t : ZMod h) (l l' : ℤ), l' ≤ l → l' ≤ K →
      Submodule.span C (Set.range fun b : {b // ty b = t ∧ l ≤ dp b} => tangent (γ b.1)) ≤
      Submodule.span C (Set.range fun b : {b // ty b = t ∧ l' ≤ dp' b} => tangent (γ' b.1)) := by
    intro t l l' hll hl'
    rw [Submodule.span_le]
    rintro _ ⟨⟨b, hb1, hb2⟩, rfl⟩
    refine htan b _ fun c hcb => Submodule.subset_span ⟨⟨c, ?_⟩, rfl⟩
    have := hge c
    rcases hcb with rfl | ⟨-, hc1, hc2⟩
    · exact ⟨hb1, by omega⟩
    · exact ⟨hc1.trans hb1, by omega⟩
  refine ⟨γ', dp', hB', fun a => ?_, fun a ha => ?_, fun i hi l hlK => ?_, fun a ha => ?_⟩
  · have := hr a
    simp only [hdp']; push_cast; split_ifs <;> omega
  · have := ho a ha
    simp only [hdp']; rw [if_neg (by omega), this]
  · push_cast at hlK
    by_cases hlK' : l = K
    · refine (Finset.card_le_card fun a ha => ?_).trans (hD i)
      obtain ⟨-, rfl, hal⟩ := Finset.mem_filter.1 ha
      by_contra haD
      simp only [hdp'] at hal
      split_ifs at hal with h1
      · omega
      · exact h1 ⟨by omega, haD⟩
    · refine (Finset.card_le_card fun a ha => ?_).trans (hc i hi l (by omega))
      obtain ⟨-, hai, hal⟩ := Finset.mem_filter.1 ha
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hai, ?_⟩
      simp only [hdp'] at hal
      split_ifs at hal with h1
      · omega
      · exact hal
  · have ha0 : 0 ≤ dp a := by
      simp only [hdp'] at ha
      split_ifs at ha with h1 <;> omega
    refine ⟨(Submodule.mem_bot C).1 (hlc a 1 ⊥ fun b hb => (Submodule.mem_bot C).2
      (hl b ?_).1), ?_⟩
    · rcases hb with rfl | ⟨-, -, hb⟩ <;> omega
    · by_cases h1 : dp a = K ∧ a ∉ D (ty a)
      · have e : dp' a = K + 1 := if_pos h1
        exact hspan _ K _ (by omega) (by omega) (hW a h1.1 h1.2)
      · have e : dp' a = dp a := if_neg h1
        have := hr a
        refine hlc a 2 _ fun b hb => ?_
        rcases hb with rfl | ⟨haK, hb1, hb2⟩
        · exact hspan _ _ _ (by omega) (by omega) (hl b ha0).2
        · have hb := (hl b (by omega)).2
          rw [← hb1]
          exact hspan _ _ _ (by omega) (by omega) hb
end GlobalTheory.DepthStages
