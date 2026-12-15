-- Prove2me | solution 1 for LangtonsAnt.brunBelow_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:50.245872+00:00
-- url     : https://prove2.me/submissions/ac9f0c77-b4b4-4d96-8e21-60ad90ef489f

import Definitions.hex_b5.hex_fe.Def_LangtonsAnt_Bitmask
import Theorems.hex_b4.hex_5b.Thm_LangtonsAnt_abs_bstep

/-
A computable model of the ant, and the proof that it simulates the real one.

The grid is stored as one natural number (bit `k` set = the cell with key `k` is
black). Cell `(x, y)` has key `(x + y + 64) * 128 + (x + 64)`; the cells with
`-64 ≤ x < 64` and `x + y ≥ -64` (the window) are in bijection with the natural
numbers. With this numbering, and away from the boundary of the window,

* a step north / east / south / west changes the key by `+128 / +129 / -128 / -129`;
* the translation by `(-2, -2)` changes the key by `-514`;
* a cell lies in the half-plane `x + y ≤ -25` exactly when its key is below `5120`.

Lean's kernel computes with natural numbers natively, so statements about this
model can be checked by plain evaluation (`decide +kernel`).
-/

namespace LangtonsAnt

/-! ### Keys and cells -/

/-- Keys below `5120` are the cells of the half-plane `x + y ≤ -25`. -/
theorem cellOf_below (k : Nat) (h : k < 5120) : (cellOf k).x + (cellOf k).y ≤ -25 := by
  simp only [cellOf]; omega

/-! ### The computable ant -/

/-- Flipping bit `k` changes bit `i` exactly when `i = k`. -/
theorem testBit_flip (g k i : Nat) :
    (g ^^^ (1 <<< k)).testBit i = (g.testBit i ^^ decide (k = i)) := by
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-! ### Black cells stay inside the window -/

theorem clean_bstep (b : BState) (h : Interior b.key) (hc : Clean b.grid) : Clean (bstep b).grid := by
  intro i hi
  have hi' : (b.grid.testBit i ^^ decide (b.key = i)) = true := by
    rw [← testBit_flip]; exact hi
  by_cases e : b.key = i
  · exact e ▸ h
  · apply hc
    simpa [e] using hi'

/-! ### Runs -/

/-! ### Bit masks of explicit lists of keys -/

/-! ### The finite check behind hypothesis (H2) -/

end LangtonsAnt

open LangtonsAnt in
theorem solution : ∀ (n : Nat) (b b' : BState), brunBelow n b = some b' → Clean b.grid →
    (run n b.abs = b'.abs ∧ Clean b'.grid) ∧
    ∀ j, j < n → (run j b.abs).pos.x + (run j b.abs).pos.y ≤ -25 := by
  intro n
  induction n with
  | zero =>
    intro b b' h hc
    simp only [brunBelow, Option.some.injEq] at h
    subst h
    exact ⟨⟨rfl, hc⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    intro b b' h hc
    simp only [brunBelow] at h
    split at h
    · rename_i hi
      obtain ⟨hrun, hpath⟩ := ih (bstep b) b' h (clean_bstep b hi.1 hc)
      rw [abs_bstep b hi.1] at hrun hpath
      refine ⟨hrun, ?_⟩
      intro j hj
      cases j with
      | zero => exact cellOf_below b.key hi.2
      | succ j => exact hpath j (by omega)
    · cases h
