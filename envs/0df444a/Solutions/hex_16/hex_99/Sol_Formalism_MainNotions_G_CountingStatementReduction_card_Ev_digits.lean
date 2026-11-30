-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.card_Ev_digits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:07:23.28239+00:00
-- url     : https://prove2.me/submissions/a429463b-ad17-49e1-a2d7-fcb5b2fb589d

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_f6.hex_81.Thm_Formalism_MainNotions_G_CountingStatementReduction_mem_Ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
open Classical
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (k a P : ℕ) (hP : 0 < P) :
    (Ev k a).card = ∑ ρ ∈ Fintype.piFinset (fun _ : Fin k => range P),
      if (∑ c, ρ c ≤ a ∧ P ∣ a - ∑ c, ρ c) then (Ev k ((a - ∑ c, ρ c) / P)).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Fin k → ℕ => fun c => e c % P)
    (t := Fintype.piFinset (fun _ : Fin k => range P))]
  · refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρ' : ∀ c, ρ c < P := fun c => Finset.mem_range.1 (Fintype.mem_piFinset.1 hρ c)
    split_ifs with hok
    · obtain ⟨hle, hdvd⟩ := hok
      symm
      refine Finset.card_bij (fun e' _ => fun c => ρ c + P * e' c) ?_ ?_ ?_
      · intro e' he'
        rw [Finset.mem_filter, mem_Ev]
        constructor
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, (mem_Ev e').1 he', Nat.mul_div_cancel' hdvd]
          omega
        · funext c
          show (ρ c + P * e' c) % P = ρ c
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hρ' c)]
      · intro e1 _ e2 _ h
        funext c
        have := congrFun h c
        have h2 : P * e1 c = P * e2 c := by omega
        exact Nat.eq_of_mul_eq_mul_left hP h2
      · intro e he
        rw [Finset.mem_filter, mem_Ev] at he
        obtain ⟨hs, hm⟩ := he
        have hdec : ∀ c, e c = ρ c + P * (e c / P) := by
          intro c
          have h1 := congrFun hm c
          rw [← h1]
          exact (Nat.mod_add_div _ _).symm
        refine ⟨fun c => e c / P, ?_, ?_⟩
        · rw [mem_Ev]
          have h3 : a = ∑ c, ρ c + P * ∑ c, e c / P := by
            rw [← hs, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun c _ => hdec c
          have h4 : a - ∑ c, ρ c = P * ∑ c, e c / P := by omega
          rw [h4, Nat.mul_div_cancel_left _ hP]
        · funext c
          exact (hdec c).symm
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hm
      apply hok
      have hs := (mem_Ev e).1 he
      have hdec : ∀ c, e c = ρ c + P * (e c / P) := by
        intro c
        have h1 := congrFun hm c
        rw [← h1]
        exact (Nat.mod_add_div _ _).symm
      have h3 : a = ∑ c, ρ c + P * ∑ c, e c / P := by
        rw [← hs, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => hdec c
      refine ⟨by omega, ⟨∑ c, e c / P, by omega⟩⟩
  · intro e _
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro c
    exact Finset.mem_range.2 (Nat.mod_lt _ hP)
end Formalism.MainNotions.G.CountingStatementReduction
