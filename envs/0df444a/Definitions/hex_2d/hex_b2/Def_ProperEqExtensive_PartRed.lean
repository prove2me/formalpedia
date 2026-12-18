-- Prove2me | Definitions.hex_2d.hex_b2.Def_ProperEqExtensive_PartRed
-- name    : ProperEqExtensive_PartRed
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T07:16:05.954952+00:00
-- url     : https://prove2.me/theorems/2db2aeda-6886-5b18-a807-6e6501c835dc
-- title:
--   The explicit Partition game of Theorem 3.3
-- statement:
--   The explicit two-player identical-interest polytope game used in the proof of Theorem 3.3 (arXiv:2602.10096v1, p. 8, PDF p. 10), written as an instance of the class of Theorem 3.3.
--
--   Let $w \in \mathbb Z^d$ be a Partition instance. Player 1 chooses $(t, z) \in \mathbb R \times \mathbb R^d$ in the polytope
--
--   $$
--   X = \{(t,z) : 0 \le t \le 1,\ |z_i| \le 1 - t \ (i = 1, \dots, d),\ \langle w, z\rangle \le 1 - t\},
--   $$
--
--   given by the $2d + 3$ explicit linear constraints $-t \le 0$, $t \le 1$, $t + z_i \le 1$, $t - z_i \le 1$ and $t + \langle w, z\rangle \le 1$. Player 2 has the pure strategies $0, 1$, and both players receive
--
--   $$
--   u((t,z), y) = -\tfrac12 t + \langle w, z\rangle + \frac{Y}{3(1 + \|w\|_1)}\,\bigl(1 - \langle w, z\rangle - 2t\bigr),
--   $$
--
--   where $Y = y$ for the unflipped instance and $Y = 1 - y$ for the flipped instance (player 2's two labels exchanged). The utility is given as an explicit multilinear arithmetic circuit with gates input, rational constant, $+$ and $\times$, of $4d + 21$ gates.
--
--   The unflipped instance is the game of the paper; the flipped one serves the NP-hardness half of Theorem 3.3, the unflipped one its coNP-hardness half.
-- source:
--   arXiv:2602.10096v1, proof of Theorem 3.3, p. 8 (PDF p. 10)

import Mathlib
import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard

noncomputable section

namespace ProperEqExtensive

open Classical

/-! ### The explicit polytope game of the Partition reduction (proof of Theorem 3.3) -/

/-- Constraint matrix of player 1's polytope `X = {(t,z) : 0 ≤ t ≤ 1, |z_i| ≤ 1 − t,
⟨w,z⟩ ≤ 1 − t}`: row `0` is `−t ≤ 0`, row `1` is `t ≤ 1`, rows `2 + 2i` and `3 + 2i` are
`t + z_i ≤ 1` and `t − z_i ≤ 1`, and the last row `2d + 2` is `t + ⟨w,z⟩ ≤ 1`. -/
def partA {d : ℕ} (w : Fin d → ℤ) (r : Fin (2 * d + 3)) (k : Fin (d + 1)) : ℚ :=
  if r.val = 0 then (if k.val = 0 then -1 else 0)
  else if r.val = 1 then (if k.val = 0 then 1 else 0)
  else if r.val < 2 * d + 2 then
    (if k.val = 0 then 1
      else if k.val = (r.val - 2) / 2 + 1 then (if (r.val - 2) % 2 = 0 then 1 else -1) else 0)
  else (if h : k.val = 0 then 1 else ((w ⟨k.val - 1, by have := k.isLt; omega⟩ : ℤ) : ℚ))

/-- Right-hand sides of the constraints: `0` for row `0`, `1` otherwise. -/
def partB {d : ℕ} (r : Fin (2 * d + 3)) : ℚ := if r.val = 0 then 0 else 1

/-- The gate list of the utility circuit. Inputs: `0` is `t`, `1 + i` is `z_i`, `d + 1` is `y`.
Gates `0–4` compute `Y = a + b·y`, gate `5` is `t`, gates `6, …, 4d + 6` accumulate
`L = ⟨w, z⟩` (block `i` occupies gates `7 + 4i, …, 10 + 4i`), and the last fourteen gates
(from `q = 4d + 7`) compute `−t/2 + L + (c·Y)·(1 − L − 2t)`; the output is gate `4d + 20`. -/
def partGates {d : ℕ} (w : Fin d → ℤ) (a b c : ℚ) : List Gate :=
  [Gate.input (d + 1), Gate.const b, Gate.mul 1 0, Gate.const a, Gate.add 3 2, Gate.input 0,
    Gate.const 0] ++
  (List.ofFn fun i : Fin d =>
    [Gate.input (i.val + 1), Gate.const ((w i : ℤ) : ℚ), Gate.mul (7 + 4 * i.val + 1) (7 + 4 * i.val),
      Gate.add (6 + 4 * i.val) (7 + 4 * i.val + 2)]).flatten ++
  [Gate.const (-1 / 2), Gate.mul (4 * d + 7) 5, Gate.const (-1), Gate.mul (4 * d + 9) (4 * d + 6),
    Gate.const (-2), Gate.mul (4 * d + 11) 5, Gate.const 1, Gate.add (4 * d + 13) (4 * d + 10),
    Gate.add (4 * d + 14) (4 * d + 12), Gate.const c, Gate.mul (4 * d + 16) 4,
    Gate.mul (4 * d + 17) (4 * d + 15), Gate.add (4 * d + 8) (4 * d + 6),
    Gate.add (4 * d + 19) (4 * d + 18)]

/-- `‖w‖₁` as a rational number. -/
def wnorm1Q {d : ℕ} (w : Fin d → ℤ) : ℚ := ∑ i, |((w i : ℤ) : ℚ)|

/-- The utility circuit: `u(x, y) = ũ(t,z) + Y/(3(1 + ‖w‖₁)) · (1 − ⟨w,z⟩ − 2t)` with
`Y = y` (`flip = false`) or `Y = 1 − y` (`flip = true`). -/
def partCirc {d : ℕ} (w : Fin d → ℤ) (flip : Bool) : Circuit :=
  ⟨d + 2, partGates w (if flip then 1 else 0) (if flip then -1 else 1) (1 / (3 * (1 + wnorm1Q w))),
    [4 * d + 20]⟩

/-- The Theorem 3.3 instance built from a Partition instance `w`: player 1's polytope is given by
`partA`, `partB`, and the common utility is `partCirc w flip`. -/
def partInst {d : ℕ} (w : Fin d → ℤ) (flip : Bool) : PolyInst :=
  ⟨d + 1, 2 * d + 3, partA w, partB, partCirc w flip⟩

end ProperEqExtensive


