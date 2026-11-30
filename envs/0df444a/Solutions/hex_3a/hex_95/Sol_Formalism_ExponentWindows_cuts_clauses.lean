-- Prove2me | solution 1 for Formalism.ExponentWindows.cuts_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:41:14.887933+00:00
-- url     : https://prove2.me/submissions/88b9cf2c-90d9-4783-95f9-7bdf39c19f60

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
import Theorems.hex_98.hex_dc.Thm_Formalism_ExponentWindows_exists_end
import Theorems.hex_6a.hex_7b.Thm_Formalism_ExponentWindows_no_three
import Theorems.hex_c5.hex_eb.Thm_Formalism_ExponentWindows_card_le_two_of_no_three

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ} [NeZero n] {thick : ZMod n → Prop} [DecidablePred thick]
namespace Formalism.ExponentWindows
theorem _root_.solution (H : ∀ a : ZMod n, thick a → ∀ k : ℕ, 1 ≤ k → k ≤ j → thick (a - k) →
      ∀ k' : ℕ, 1 ≤ k' → k' ≤ j → ¬ thick (a - k - k'))
    (S : Finset (ZMod n)) (hne : S.Nonempty)
    (hgood : ∀ c ∈ S, ∀ k : ℕ, 1 ≤ k → k ≤ j → ¬ thick (c + k))
    (hend : ∀ e, thick e → (∀ k : ℕ, 1 ≤ k → k ≤ j → ¬ thick (e + k)) → e ∈ S)
    (hpred : ∀ c ∈ S, ∃ d : ℕ, j ≤ d ∧ d ≤ 3 * j + 1 ∧ c - (d : ZMod n) ∈ S ∧
      ∀ k : ℕ, 1 ≤ k → k < d → c - (k : ZMod n) ∉ S) :
    ∃ (cuts : Finset (ZMod n)) (ell : ZMod n → ℕ), cuts.Nonempty ∧
      ∀ c ∈ cuts,
        (∀ k : ℕ, 1 ≤ k → k ≤ j → ¬ thick (c + k)) ∧
        j ≤ ell c ∧ ell c ≤ 3 * j + 1 ∧ ell c ≤ n ∧
        c - (ell c : ZMod n) ∈ cuts ∧ (∀ k : ℕ, 1 ≤ k → k < ell c → c - k ∉ cuts) ∧
        (∀ k : ℕ, k < ell c → thick (c - k) → k ≤ j) ∧
        ((Finset.range (ell c)).filter (fun k : ℕ => thick (c - (k : ZMod n)))).card ≤ 2 ∧
        (∀ k k' : ℕ, k < ell c → k' < ell c → thick (c - k) → thick (c - k') →
          k ≤ k' + j ∧ k' ≤ k + j) := by
  have hch : ∀ c, ∃ d : ℕ, c ∈ S → (j ≤ d ∧ d ≤ 3 * j + 1 ∧ c - (d : ZMod n) ∈ S ∧
      ∀ k : ℕ, 1 ≤ k → k < d → c - (k : ZMod n) ∉ S) := by
    intro c
    by_cases hc : c ∈ S
    · obtain ⟨d, hd⟩ := hpred c hc
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose ell hell using hch
  refine ⟨S, ell, hne, fun c hc => ?_⟩
  obtain ⟨hd1, hd2, hpr, hgap⟩ := hell c hc
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdn : ell c ≤ n := by
    by_contra h
    push Not at h
    exact hgap n hnpos h (by simpa using hc)
  have harc : ∀ k : ℕ, k < ell c → thick (c - k) → k ≤ j := by
    intro k hk ht
    by_contra hkj
    push Not at hkj
    obtain ⟨k'', hk''1, hk''2, hk''3⟩ := exists_end H _ ht
    have he := hend _ hk''2 hk''3
    have e : c - (k : ZMod n) + k'' = c - ((k - k'' : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega)]; ring
    rw [e] at he
    exact hgap (k - k'') (by omega) (by omega) he
  refine ⟨hgood c hc, hd1, hd2, hdn, hpr, hgap, harc, ?_, ?_⟩
  · apply card_le_two_of_no_three
    intro a b c' hab hbc _ _ hc' ta tb tc
    exact no_three H c a b c' hab hbc (harc c' (Finset.mem_range.mp hc') tc) ta tb tc
  · intro k k' hk hk' ht ht'
    have := harc k hk ht
    have := harc k' hk' ht'
    omega
end Formalism.ExponentWindows
