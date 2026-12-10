-- Prove2me | solution 1 for seed_bb1_encoding_legendre_all_iff
-- status  : ACCEPTED   (prove)
-- author  : @Kdu0309
-- created : 2026-12-10T02:39:46.0995+00:00
-- url     : https://prove2.me/submissions/a9c64645-afae-4b18-96a8-71d5928b319f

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

theorem legendre_point (n : Nat) :
    (¬ ∃ t : Nat, (SeedBB1.run (legendreMachine n) t).halted = true) ↔
      ∃ p ∈ Set.Ioo (n^2) ((n+1)^2), Nat.Prime p := by
  change (¬ Stops (!SeedBB1Progress.legendreBit n)) ↔ _
  rw [nonstops_iff, SeedBB1Progress.legendreBit, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, hprime⟩
    exact ⟨p.val, ⟨hp, p.isLt⟩, hprime⟩
  · rintro ⟨p, hp, hprime⟩
    exact ⟨⟨p, hp.2⟩, hp.1, hprime⟩

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem legendre_all_iff :
    (∀ n : Nat, 1 ≤ n → ¬ ∃ t : Nat,
      (SeedBB1.run (legendreMachine n) t).halted = true) ↔
    (∀ n : Nat, 1 ≤ n →
      ∃ p ∈ Set.Ioo (n^2) ((n+1)^2), Nat.Prime p) := by
  simp only [legendre_point]

end SeedBB1Encoding

open SeedBB1Encoding

theorem solution :
    (∀ n : Nat, 1 ≤ n → ¬ ∃ t : Nat,
      (SeedBB1.run (legendreMachine n) t).halted = true) ↔
    (∀ n : Nat, 1 ≤ n →
      ∃ p ∈ Set.Ioo (n^2) ((n+1)^2), Nat.Prime p) := by
  exact SeedBB1Encoding.legendre_all_iff
