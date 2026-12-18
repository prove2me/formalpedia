-- Prove2me | Definitions.hex_db.hex_a6.Def_PersuadeLearn_SpecialGrids
-- name    : PersuadeLearn_SpecialGrids
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:45.443756+00:00
-- url     : https://prove2.me/theorems/dba6971b-7893-571a-a30e-fa1764e73180
-- title:
--   The standard $\epsilon$-grid, the binary-signal grid and the grid with a hole (§4.1)
-- statement:
--   $\Gamma_\epsilon=\{n\epsilon:n\in\mathbb N_0,\ n\epsilon\le1\}$; the grid of conditionally i.i.d. binary symmetric signals of precision $p$, $\{p^z/(p^z+(1-p)^z):z\in\mathbb Z\}$; and the standard grid with a hole, $\{n\epsilon:n\in\mathbb N\cup\{0\},\ n\epsilon\le1,\ n\epsilon\notin(l-\epsilon',l)\}$, indexed consecutively.
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Section 4.1, pp. 20–21, and p. 23 (PDF 20–21, 23)

import Mathlib
import Definitions.hex_e5.hex_d9.Def_PersuadeLearn_Grid

open MeasureTheory

namespace PersuadeLearn

/-- The standard `ε`-grid `Γ_ε = {nε : n ∈ ℕ_0, nε ≤ 1}` (arXiv:2407.13964v1, Section 4.1, p. 20
(PDF 20)), indexed by `n`.

**Formalization Note.** p. 23 prints `nε < 1`; Appendix B uses the grid points `0` and `1`, so
the p. 20 version `nε ≤ 1` is used. Points are projected onto `[0, 1]`, which changes nothing
on the index set. -/
noncomputable def epsGrid (ε : ℝ) : Grid where
  idx := {n : ℤ | 0 ≤ n ∧ (n : ℝ) * ε ≤ 1}
  z := fun n => Set.projIcc (0 : ℝ) 1 zero_le_one ((n : ℝ) * ε)

/-- The grid of conditionally i.i.d. binary symmetric signals of precision `p`
(arXiv:2407.13964v1, Section 4.1, p. 20 (PDF 20)) when `1/2 ∈ Γ`:
`Γ = {p^z / (p^z + (1 − p)^z) : z ∈ ℤ}`, indexed by `z ∈ ℤ`. -/
noncomputable def binGrid (p : ℝ) : Grid where
  idx := Set.univ
  z := fun n => Set.projIcc (0 : ℝ) 1 zero_le_one (p ^ n / (p ^ n + (1 - p) ^ n))

/-- The `x`-coordinate of the `k`-th point of the standard grid with a hole: the points
`kε ≤ l − ε'` keep their index; after them come `n₁ε, (n₁+1)ε, …` with `n₁ = ⌈l/ε⌉` the first
multiple of `ε` that is `≥ l`. -/
noncomputable def holeGridVal (ε ε' l : ℝ) (k : ℤ) : ℝ :=
  let m : ℤ := max (⌊(l - ε') / ε⌋) (-1)
  let n₁ : ℤ := ⌈l / ε⌉
  if k ≤ m then (k : ℝ) * ε else ((k - m - 1 + n₁ : ℤ) : ℝ) * ε

/-- The standard grid with a hole (arXiv:2407.13964v1, Section 4.1, p. 21 (PDF 21)):
`Γ = {nε : n ∈ ℕ ∪ {0}, nε ≤ 1, nε ∉ (l − ε', l)}` (printed `ℕ ∩ {0}` for `ℕ ∪ {0}`),
re-indexed consecutively from `0`.

**Formalization Note.** The removed points `nε ∈ (l − ε', l)` are those with
`⌊(l − ε')/ε⌋ < n < ⌈l/ε⌉`; `holeGridVal` lists the remaining multiples of `ε` in increasing
order, and the index set keeps those `≤ 1`. -/
noncomputable def holeGrid (ε ε' l : ℝ) : Grid where
  idx := {k : ℤ | 0 ≤ k ∧ holeGridVal ε ε' l k ≤ 1}
  z := fun k => Set.projIcc (0 : ℝ) 1 zero_le_one (holeGridVal ε ε' l k)

end PersuadeLearn


