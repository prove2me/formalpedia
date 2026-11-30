-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.deg_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:12:35.827182+00:00
-- url     : https://prove2.me/submissions/acae6857-6b49-44f1-aef7-133eb9d1c908

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
variable {k : ℕ}
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution {P : Deg k → Prop} (h0 : P 0)
    (hs : ∀ m i, 0 ≤ m → P m → P (m + e i)) : ∀ m, 0 ≤ m → P m := by
  have key : ∀ n : ℕ, ∀ m : Deg k, 0 ≤ m → ∑ i, m i = (n : ℤ) → P m := by
    intro n
    induction n with
    | zero =>
      intro m hm hsum
      have : m = 0 := by
        funext i
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hm i)).1 (by simpa using hsum) i
          (Finset.mem_univ i)
      rw [this]
      exact h0
    | succ n ih =>
      intro m hm hsum
      have hex : ∃ i, 0 < m i := by
        by_contra hcon
        push Not at hcon
        have h1 : ∑ i, m i ≤ 0 := Finset.sum_nonpos (fun i _ => hcon i)
        rw [hsum] at h1
        push_cast at h1
        omega
      obtain ⟨i, hi⟩ := hex
      have h1 : 0 ≤ m - e i := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [e, Pi.zero_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp only [e, Pi.zero_apply, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
          exact hm j
      have h2 : ∑ j, (m - e i) j = (n : ℤ) := by
        have h3 : ∑ j, (e i : Deg k) j = 1 := by
          simp [e, Finset.sum_pi_single']
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum, h3]
        push_cast
        ring
      have h4 := hs (m - e i) i h1 (ih _ h1 h2)
      rwa [sub_add_cancel] at h4
  intro m hm
  have hnn : 0 ≤ ∑ i, m i := Finset.sum_nonneg (fun i _ => hm i)
  exact key (∑ i, m i).toNat m hm (by rw [Int.toNat_of_nonneg hnn])
end Formalism.MainNotions.V.Pf.V2.Calc
