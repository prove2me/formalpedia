-- Prove2me | solution 1 for AugmentedRank.halving_of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:26:43.362054+00:00
-- url     : https://prove2.me/submissions/7e52ddb7-a99b-4fd4-aa69-2b0024a78f9c

import Mathlib
import Definitions.hex_91.hex_25.Def_AR_Rounding
import Theorems.hex_96.hex_76.Thm_AugmentedRank_rounding

section
open Finset

namespace AugmentedRank

variable {n : ℕ}

variable (E : Finset (Finset (Fin n)))

variable {E}

lemma PowMem.mono {t : ℕ} {a b : Fin n → ℕ} (h : PowMem E t a) (hab : a ≤ b) : PowMem E t b := by
  obtain ⟨P, hP, hc, hs⟩ := h
  exact ⟨P, hP, hc, hs.trans hab⟩

end AugmentedRank
end

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}
theorem solution (hyp : ∀ t, 1 ≤ t → t ≤ bound E → ∀ a, SymbMem E t a → PowMem E t a) :
    Halving E := by
  classical
  intro q a h
  obtain ⟨P, hP, hc, hs⟩ := h
  have := rounding hyp (fun x : P => (x : Finset (Fin n))) (fun x => hP _ Multiset.coe_mem) univ
  rw [card_univ, Multiset.card_coe, hc,
    show (2 * q + 1 + 1) / 2 = q + 1 by omega] at this
  refine this.mono fun i => ?_
  have hsum : ∑ x : P, ind (x : Finset (Fin n)) = (P.map ind).sum := by
    rw [Finset.sum_eq_multiset_sum, Multiset.map_univ P ind]
  have := hs i
  simp only [half, hsum, Pi.smul_apply, smul_eq_mul] at this ⊢
  omega
