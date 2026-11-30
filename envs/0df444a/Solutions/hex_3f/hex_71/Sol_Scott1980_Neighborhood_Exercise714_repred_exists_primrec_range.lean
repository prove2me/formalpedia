-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise714.repred_exists_primrec_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:41:03.893139+00:00
-- url     : https://prove2.me/submissions/2d9c4623-3782-45cf-93af-44226b6ce9c3

import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_ba.hex_d1.Thm_Domain_Recursive_isOne_eq_one_iff
import Theorems.hex_c5.hex_b6.Thm_Domain_Recursive_isOne_le_one
import Theorems.hex_ae.hex_ef.Thm_Domain_Recursive_primrec_isOne
import Theorems.hex_9e.hex_37.Thm_Domain_Recursive_primrec_selectFn


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise714
open NeighborhoodSystem Domain.Recursive Scott1980.Neighborhood
namespace Scott1980.Neighborhood.Exercise714
theorem _root_.solution {p : ℕ → Prop} (hp : REPred p) {a : ℕ} (ha : p a) :
    ∃ r : ℕ → ℕ, Nat.Primrec r ∧ ∀ n, p n ↔ ∃ i, r i = n := by
  obtain ⟨q, ⟨qc, hqcp, hqcs⟩, hqe⟩ := hp
  refine ⟨fun w => selectFn (isOne (qc w)) w.unpair.2 a,
    primrec_selectFn (primrec_isOne.comp hqcp) Nat.Primrec.right (Nat.Primrec.const a), ?_⟩
  -- Every value of the enumerator lies in `p`.
  have hrw_mem : ∀ w, p (selectFn (isOne (qc w)) w.unpair.2 a) := by
    intro w
    rcases (show isOne (qc w) = 0 ∨ isOne (qc w) = 1 by
        have := isOne_le_one (qc w); omega) with h0 | h1
    · rw [h0, selectFn_zero]; exact ha
    · rw [h1, selectFn_one]
      have hqw : q w := (hqcs w).mpr ((isOne_eq_one_iff (qc w)).mp h1)
      rw [hqe w.unpair.2]
      exact ⟨w.unpair.1, by rw [pair_unpair]; exact hqw⟩
  intro n
  constructor
  · intro hpn
    rw [hqe n] at hpn
    obtain ⟨i, hi⟩ := hpn
    refine ⟨Nat.pair i n, ?_⟩
    show selectFn (isOne (qc (Nat.pair i n))) (Nat.pair i n).unpair.2 a = n
    have hqc1 : isOne (qc (Nat.pair i n)) = 1 := (isOne_eq_one_iff _).mpr ((hqcs _).mp hi)
    rw [hqc1, selectFn_one, unpair_pair_snd]
  · rintro ⟨w, rfl⟩
    exact hrw_mem w
end Scott1980.Neighborhood.Exercise714
