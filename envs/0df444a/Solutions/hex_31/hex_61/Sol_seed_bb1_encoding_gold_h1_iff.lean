-- Prove2me | solution 1 for seed_bb1_encoding_gold_h1_iff
-- status  : ACCEPTED   (prove)
-- author  : @Kdu0309
-- created : 2026-12-10T02:37:39.138435+00:00
-- url     : https://prove2.me/submissions/1e6d2cf1-1d51-4b39-963c-5eadd94bcae6

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core

namespace SeedBB1

theorem initial_ahead (M : Machine) : ahead M initial := by
  exact ⟨rfl, fun _ _ => rfl⟩

end SeedBB1

namespace SeedBB1

theorem step_ahead (M : Machine) (h : M.onZero.stop = false)
    (c : Config) (hc : ahead M c) : ahead M (step M c) := by
  rcases hc with ⟨hh, hb⟩
  have hz : c.tape c.head = false := by
    apply hb
    split <;> omega
  simp only [step, hh, Bool.false_eq_true, if_false, hz]
  refine ⟨h, ?_⟩
  intro i hi
  by_cases hd : M.onZero.right = true
  · simp [hd] at hi
    have hne : i ≠ c.head := by omega
    simp only [hne, if_false]
    apply hb
    simp [hd]
    omega
  · have hf : M.onZero.right = false := by
      cases he : M.onZero.right <;> simp_all
    simp [hf] at hi
    have hne : i ≠ c.head := by omega
    simp only [hne, if_false]
    apply hb
    simp [hf]
    omega

end SeedBB1

namespace SeedBB1

theorem run_ahead (M : Machine) (h : M.onZero.stop = false)
    (k : Nat) : ahead M (run M k) := by
  induction k with
  | zero => exact initial_ahead M
  | succ k ih => exact step_ahead M h _ ih

end SeedBB1

namespace SeedBB1

theorem accepts_correct (M : Machine) :
    accepts M = true ↔ ∃ k : Nat, (run M k).halted = true := by
  constructor
  · intro h
    exact ⟨1, by simpa [run, step, initial, accepts] using h⟩
  · rintro ⟨k, hk⟩
    cases h : M.onZero.stop with
    | false =>
      have hh := (run_ahead M h k).1
      rw [hh] at hk
      contradiction
    | true => exact h

end SeedBB1

namespace SeedBB1

theorem encode_correct (b : Bool) : accepts (encode b) = b := rfl

end SeedBB1

namespace SeedBB1Encoding

theorem stops_iff (b : Bool) : Stops b ↔ b = true := by
  unfold Stops
  rw [← SeedBB1.accepts_correct, SeedBB1.encode_correct]

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem nonstops_iff (b : Bool) : (¬ Stops (!b)) ↔ b = true := by
  rw [stops_iff]
  cases b <;> decide

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem neg_eq_false_iff (b : Bool) : (!b) = false ↔ b = true := by
  cases b <;> decide

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem gold_h1_iff :
    (∀ k : Nat, ¬ ∃ t : Nat, (SeedBB1.run (goldMachine (4*k+4)) t).halted = true) ↔
    (∀ k : Nat, (!decide (∃ p : Fin (4*k+5), ∃ q : Fin (4*k+5),
      Nat.Prime p.val ∧ Nat.Prime q.val ∧ 4*k+4 = p.val+q.val)) = false) := by
  change (∀ k : Nat, ¬ Stops (!SeedGoldbachBB.pairExists (4*k+4))) ↔ _
  simp only [nonstops_iff, neg_eq_false_iff, SeedGoldbachBB.pairExists]

end SeedBB1Encoding

open SeedBB1Encoding

theorem solution :
    (∀ k : Nat, ¬ ∃ t : Nat, (SeedBB1.run (goldMachine (4*k+4)) t).halted = true) ↔
    (∀ k : Nat, (!decide (∃ p : Fin (4*k+5), ∃ q : Fin (4*k+5),
      Nat.Prime p.val ∧ Nat.Prime q.val ∧ 4*k+4 = p.val+q.val)) = false) := by
  exact SeedBB1Encoding.gold_h1_iff
