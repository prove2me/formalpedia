-- Prove2me | Definitions.hex_16.hex_3f.Def_CCT_TraceExample
-- name    : CCT_TraceExample
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:04:26.285552+00:00
-- url     : https://prove2.me/theorems/163fbda7-49a6-4bcf-837f-2c5d4658e402
-- title:
--   Section 4.1 example graph: root $r$, hub $h$ and pairs $(a_i,b_i)$
-- statement:
--   The rooted digraph from the example "Tracing a missed optimum through the schedule" in Section 4.1.
--
--   There is a root $r$, a vertex $h$, and $P$ disjoint pairs $(a_i,b_i)$; the paper takes $P=128$. The arcs are:
--
--   - $r\to h$ of capacity $87$;
--   - $r\to a_i$ of capacity $17$;
--   - $a_i\to b_i$ and $b_i\to a_i$ of capacity $101$;
--   - $a_i\to h$ and $b_i\to h$ of capacity $1$.
--
--   The type `TV P` $=\mathrm{Bool}\oplus(\mathrm{Fin}\,P\times\mathrm{Bool})$ encodes the vertices: `inl false` is $r$, `inl true` is $h$, `inr (i, true)` is $a_i$ and `inr (i, false)` is $b_i$. The function `cap u v` is the capacity of the arc $u\to v$ (zero if absent), and
--   $$\mathrm{enter}(X)=\sum_{v\in X}\sum_{u\notin X}\mathrm{cap}(u,v)$$
--   is the entering capacity of a vertex set $X$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, paragraph 'Tracing a missed optimum through the schedule'.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace ChenCapacityTerminals.Exact.Trace

/-- Vertices of the Section 4.1 example: `inl false` is the root `r`, `inl true` is `h`,
`inr (i, true)` is `a_i` and `inr (i, false)` is `b_i`. -/
abbrev TV (P : ℕ) := Bool ⊕ (Fin P × Bool)

/-- Arc capacities: `r → h` has 87, `r → a_i` has 17, both arcs between `a_i, b_i` have 101,
and every pair vertex sends one unit to `h`. -/
def cap {P : ℕ} : TV P → TV P → ℕ
  | .inl false, .inl true => 87
  | .inl false, .inr (_, true) => 17
  | .inr (i, x), .inr (j, y) => if i = j ∧ x ≠ y then 101 else 0
  | .inr _, .inl true => 1
  | _, _ => 0

/-- Entering capacity of a vertex set `X`. -/
def enter {P : ℕ} (X : Finset (TV P)) : ℕ :=
  ∑ v ∈ X, ∑ u ∈ Xᶜ, cap u v

@[simp] theorem cap_r_h {P : ℕ} : cap (P := P) (.inl false) (.inl true) = 87 := rfl
@[simp] theorem cap_r_a {P : ℕ} (i : Fin P) : cap (.inl false) (.inr (i, true)) = 17 := rfl
@[simp] theorem cap_r_b {P : ℕ} (i : Fin P) : cap (.inl false) (.inr (i, false)) = 0 := rfl
@[simp] theorem cap_pair {P : ℕ} (i j : Fin P) (x y : Bool) :
    cap (.inr (i, x)) (.inr (j, y)) = if i = j ∧ x ≠ y then 101 else 0 := rfl
@[simp] theorem cap_pair_h {P : ℕ} (p : Fin P × Bool) : cap (.inr p) (.inl true) = 1 := by
  obtain ⟨i, x⟩ := p; rfl
@[simp] theorem cap_to_r {P : ℕ} (u : TV P) : cap u (.inl false) = 0 := by
  rcases u with (_ | _) | ⟨i, x⟩ <;> rfl
@[simp] theorem cap_h_out {P : ℕ} (v : TV P) : cap (.inl true) v = 0 := by
  rcases v with (_ | _) | ⟨i, _ | _⟩ <;> rfl
@[simp] theorem cap_r_r {P : ℕ} : cap (P := P) (.inl false) (.inl false) = 0 := rfl

end ChenCapacityTerminals.Exact.Trace


