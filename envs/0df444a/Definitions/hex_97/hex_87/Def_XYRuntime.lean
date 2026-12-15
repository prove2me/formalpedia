-- Prove2me | Definitions.hex_97.hex_87.Def_XYRuntime
-- name    : XYRuntime
-- status  : Definition
-- author  : @orz
-- created : 2026-12-15T19:38:49.68268+00:00
-- url     : https://prove2.me/theorems/97875df8-9111-5f42-9635-feca3f103612
-- title:
--   Las Vegas sorting and running time
-- statement:
--   Output permutation, execution, survival probabilities, truncated expectations and time scale for sorting the sum table.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Definitions.hex_f3.hex_f5.Def_XYMachine
import Mathlib.Data.Fintype.BigOperators

namespace XYSort

variable {n : ℕ}

def sortedOutput (X Y : Fin n → ℝ) (s : State) : Prop :=
  ∃ order : Fin (n^2) ≃ (Fin n × Fin n),
    (∀ k, s.mem (2*k.val) = (order k).1.val ∧
          s.mem (2*k.val+1) = (order k).2.val) ∧
    Monotone (fun k => X (order k).1 + Y (order k).2)

noncomputable def run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) :
    ℕ → State
  | 0 => start n
  | t+1 => step P X Y (run P X Y tape t) (tape t)

noncomputable def survival (P : Program) (X Y : Fin n → ℝ) : ℕ → State → ℝ
  | 0, s => if halted P s then 0 else 1
  | t+1, s => (∑ w : Fin (radix P n), survival P X Y t (step P X Y s w)) /
      (radix P n : ℝ)

noncomputable def tailProb (P : Program) (X Y : Fin n → ℝ) (t : ℕ) : ℝ :=
  survival P X Y t (start n)

def meanAtMost (P : Program) (X Y : Fin n → ℝ) (bound : ℕ) : Prop :=
  ∀ t : ℕ, ∑ i ∈ Finset.range t, tailProb P X Y i ≤ (bound : ℝ)

def lasVegas (P : Program) : Prop :=
  ∀ (m : ℕ) (X Y : Fin m → ℝ),
    2*m^2 ≤ radix P m ∧
    (∀ (tape : ℕ → Fin (radix P m)) (t : ℕ),
      halted P (run P X Y tape t) = true → sortedOutput X Y (run P X Y tape t)) ∧
    ∃ b, meanAtMost P X Y b

def budget (n : ℕ) : ℕ := n^2 * (Nat.log 2 (Nat.log 2 n) + 1)

end XYSort


