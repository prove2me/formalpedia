-- Prove2me | solution 1 for LangtonsAnt.lock_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:50.670171+00:00
-- url     : https://prove2.me/submissions/f9a45e16-1884-42d9-90cc-fba57e5cf529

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
theorem solution : ∀ (n : Nat) (a b a' : BState), lock n a b = some a' → Clean a.grid →
    (run n a.abs = a'.abs ∧ Clean a'.grid) ∧
    ∀ j, j < n → (run j b.abs).pos = (run j a.abs).pos + ⟨-2, -2⟩ := by
  intro n
  induction n with
  | zero =>
    intro a b a' h hc
    simp only [lock, Option.some.injEq] at h
    subst h
    exact ⟨⟨rfl, hc⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    intro a b a' h hc
    simp only [lock] at h
    split at h
    · rename_i hi
      obtain ⟨hia, hib, hkey⟩ := hi
      obtain ⟨hrun, hpos⟩ := ih (bstep a) (bstep b) a' h (clean_bstep a hia hc)
      rw [abs_bstep a hia] at hrun hpos
      rw [abs_bstep b hib] at hpos
      refine ⟨hrun, ?_⟩
      intro j hj
      cases j with
      | zero =>
        show cellOf b.key = cellOf a.key + ⟨-2, -2⟩
        have e : b.key = a.key - 514 := by omega
        rw [e]
        exact cellOf_sub_514 a.key hia
      | succ j => exact hpos j (by omega)
    · cases h
