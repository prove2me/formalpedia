-- Prove2me | solution 1 for KPathInertiaSylvesterCore.thm3_even_k_sherman_morrison_mobius_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:24:03.811509+00:00
-- url     : https://prove2.me/submissions/91ab135c-8158-4310-8f21-f6f049f82d53

theorem solution (k t : Nat) (hk : 2 ≤ k) :
    -- (a) Strictly positive Sherman-Morrison determinant numerator
    ((((t * k + 1) * (k + 1) : Nat) : Int) - ((t * k * k : Nat) : Int) = (((t + 1) * k + 1 : Nat) : Int)) ∧
    (0 < (t + 1) * k + 1) ∧
    -- (b) Cleared-denominator Mobius recurrence: 2*((t+1)k+1) + 2*t = 2*(t+1)*(k+1)
    (2 * ((t + 1) * k + 1) + 2 * t = 2 * (t + 1) * (k + 1)) ∧
    -- (c) Border-Schur rank-2 splitting: k^2 - 1 = (k - 1)*(k + 1)
    (((k * k : Nat) : Int) - 1 = (((k - 1) * (k + 1) : Nat) : Int)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnat : (t * k + 1) * (k + 1) = t * k * k + ((t + 1) * k + 1) := by
      calc
        (t * k + 1) * (k + 1)
            = (t * k + 1) * k + (t * k + 1) * 1 := Nat.mul_add (t * k + 1) k 1
        _ = t * k * k + 1 * k + (t * k + 1) := by rw [Nat.add_mul (t * k) 1 k, Nat.mul_one]
        _ = t * k * k + (t * k + k + 1) := by omega
        _ = t * k * k + ((t + 1) * k + 1) := by rw [Nat.add_mul t 1 k, Nat.one_mul]
    omega
  · omega
  · have hmul : (t + 1) * (k + 1) = (t + 1) * k + (t + 1) := by
      rw [Nat.mul_add (t + 1) k 1, Nat.mul_one]
    have h2 : 2 * (t + 1) * (k + 1) = 2 * ((t + 1) * (k + 1)) := Nat.mul_assoc 2 (t + 1) (k + 1)
    rw [h2, hmul]
    omega
  · cases k with
    | zero => omega
    | succ p =>
      have hnat : (p + 1) * (p + 1) = p * (p + 2) + 1 := by
        calc
          (p + 1) * (p + 1) = (p + 1) * p + (p + 1) := by rw [Nat.mul_add (p + 1) p 1, Nat.mul_one]
          _ = p * (p + 1) + p + 1 := by rw [Nat.mul_comm (p + 1) p]; omega
          _ = p * (p + 2) + 1 := by
            have : p * (p + 2) = p * (p + 1) + p := by
              rw [show p + 2 = (p + 1) + 1 from rfl, Nat.mul_add p (p + 1) 1, Nat.mul_one]
            omega
      change (((p + 1) * (p + 1) : Nat) : Int) - 1 = ((p * (p + 2) : Nat) : Int)
      omega
