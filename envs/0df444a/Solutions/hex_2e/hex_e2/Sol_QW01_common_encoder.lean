-- Prove2me | solution 1 for QW01.common_encoder
-- status  : ACCEPTED   (prove)
-- author  : @mprotti
-- created : 2026-12-18T01:00:00.022501+00:00
-- url     : https://prove2.me/submissions/ddb635ca-3c43-4620-b19b-6d421b1ae96c

import Definitions.hex_fc.hex_09.Def_QW01_recovers
import Theorems.hex_c9.hex_ad.Thm_QW01_pair_encoder
import Theorems.hex_b0.hex_d1.Thm_QW01_realization
import Theorems.hex_15.hex_0d.Thm_QW01_triple_obstruction

/- Assembly -/
namespace QW01

/-- Combine three milestone statements. The intermediate receiver calculation
is for deriving the milestones, not an extra premise of this implication. -/
theorem assemble
    (realize : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ i : Fin 3, ∃ U : Gates p, valid i U)
    (pair : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ i j : Fin 3, i ≠ j →
      ∃ (m : ℕ) (E : Encoder p m), tp E ∧
        ∀ h : Fin 3, (h = i ∨ h = j) → ∀ U : Gates p, valid h U → recovers E U)
    (triple : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ U : Fin 3 → Gates p, (∀ i, valid i (U i)) →
        ¬ ∃ (m : ℕ) (E : Encoder p m), tp E ∧ ∀ i : Fin 3, recovers E (U i))
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (∀ i : Fin 3, ∃ U : Gates p, valid i U) ∧
    ∀ S : Finset (Fin 3), S.Nonempty →
      (S.card ≤ 2 →
        ∃ (m : ℕ) (E : Encoder p m), tp E ∧
          ∀ i ∈ S, ∀ U : Gates p, valid i U → recovers E U) ∧
      (S.card = 3 →
        ∀ U : Fin 3 → Gates p, (∀ i, valid i (U i)) →
          ¬ ∃ (m : ℕ) (E : Encoder p m), tp E ∧
            ∀ i ∈ S, recovers E (U i)) := by
  refine ⟨realize p hp, ?_⟩
  intro S hS
  constructor
  · intro small
    have cover : ∃ i j : Fin 3, i ≠ j ∧ ∀ h ∈ S, h = i ∨ h = j := by
      rcases small.eq_or_lt with two | lt
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp two
        exact ⟨i, j, hij, fun h hh => by simpa only [Finset.mem_insert, Finset.mem_singleton] using hh⟩
      · have one : S.card = 1 := Nat.le_antisymm (Nat.le_of_lt_succ lt) (Finset.card_pos.mpr hS)
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp one
        obtain ⟨j, hji⟩ := exists_ne i
        exact ⟨i, j, hji.symm, fun _ hh => Or.inl (Finset.mem_singleton.mp hh)⟩
    obtain ⟨i, j, hij, hc⟩ := cover
    obtain ⟨m, E, hE, works⟩ := pair p hp i j hij
    exact ⟨m, E, hE, fun h hh => works h (hc h hh)⟩
  · intro three U hU bad
    obtain ⟨m, E, hE, works⟩ := bad
    have full : S = Finset.univ := S.eq_univ_of_card (three.trans (Fintype.card_fin 3).symm)
    exact triple p hp U hU ⟨m, E, hE, fun i => works i (full.symm ▸ Finset.mem_univ i)⟩

end QW01

/- CommonEncoder -/
namespace QW01
end QW01

open QW01

theorem solution (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (∀ i : Fin 3, ∃ U : Gates p, valid i U) ∧
    ∀ S : Finset (Fin 3), S.Nonempty →
      (S.card ≤ 2 →
        ∃ (m : ℕ) (E : Encoder p m), tp E ∧
          ∀ i ∈ S, ∀ U : Gates p, valid i U → recovers E U) ∧
      (S.card = 3 →
        ∀ U : Fin 3 → Gates p, (∀ i, valid i (U i)) →
          ¬ ∃ (m : ℕ) (E : Encoder p m), tp E ∧
            ∀ i ∈ S, recovers E (U i)) := by
  exact assemble realization pair_encoder triple_obstruction p hp
