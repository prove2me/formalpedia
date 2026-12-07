-- Prove2me | Definitions.hex_b6.hex_5f.Def_GeneralQPA_PathGraphs
-- name    : GeneralQPA_PathGraphs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:06.100486+00:00
-- url     : https://prove2.me/theorems/b65fa302-c544-5737-8cc8-c51e84593b8d
-- title:
--   Path graphs, the path-graph parametrization and the geometric law $G(r)$
-- statement:
--   A **path graph** (Definition S4.1) is a family of $d$ disjoint directed paths tiling the Gelfand–Tsetlin vertex set $V=\{(i,j):1\le i\le j\le d\}$, path $a$ running from level $a$ to level $d$ with steps of type $\backslash$ ($(i,j)\to(i,j+1)$) or $/$ ($(i,j)\to(i+1,j+1)$). For a pattern $\{w\}$, the **edge variables** (Definition S4.2) are $t_{a,b}=|w_{\gamma_{a,b-1}}-w_{\gamma_{a,b}}|$; their range is the admissible domain $W_{[\varsigma]}\subseteq\mathbb Z^{d(d-1)/2}_{\ge0}$. For a spectrum $q$ with distinct entries the path graph is the one ordered by decreasing $q$ (Corollary S4.5), the **edge ratios** are $r_{a,b}=\min(q_a/q_b,q_b/q_a)$, and $G(r)$ is the product geometric law $\Pr(t)=\prod_{a,b}(1-r_{a,b})r_{a,b}^{t_{a,b}}$. Weyl averages of functions of $t$ are the Weyl averages of the corresponding functions of patterns.
--
--   **Formalization Note** A path graph is encoded by $\gamma(a,b)$, the (0-based) row of path $a$ at level $b$.
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Definitions S4.1–S4.2, Eqs. (S83)–(S86), (S99)–(S101), (S108) (PDF 33–37)

import Mathlib
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

/-!
# Path graphs, the path-graph parametrization of GT patterns, and the geometric law `G(r)`

Li, Theil, Harrow, Chuang, arXiv:2605.21570v2, Section S4 A (PDF 33–37): Definitions S4.1–S4.2,
Eqs. (S83)–(S86), (S99)–(S101), (S108).

**Indexing (0-based).** The GT vertex `(i, j)`, `1 ≤ i ≤ j ≤ d` (row `i`, level `j`), is the Lean
pair `(i − 1, j − 1)`. A path graph is encoded by `γ : Fin d → Fin d → ℕ`, where `γ a b` is the
(0-based) row of the vertex of path `a` at level `b` (`a ≤ b`); path `a` runs from level `a` to the
top level `d − 1`, and path `d − 1` is the single terminal vertex `γ_{d,d}`. An edge `⟨a, b⟩`
(`a < b`) of path `a` joins its vertices at levels `b − 1` and `b`; it is of type `\` when the row
stays the same (`(i, j) •−• (i, j+1)`) and of type `/` when it increases by one
(`(i, j) •−• (i+1, j+1)`).
-/

noncomputable section

namespace GeneralQPA

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

/-- The edge labels `⟨a, b⟩`, `a < b` (`D = d(d−1)/2` of them). -/
abbrev Edge (d : ℕ) := {e : Fin d × Fin d // e.1 < e.2}

/-- The level `b − 1` of the lower end of the edge `⟨a, b⟩`. -/
def Edge.prevLevel {d : ℕ} (e : Edge d) : Fin d := ⟨e.1.2.val - 1, by have := e.1.2.isLt; omega⟩

/-- Definition S4.1: `γ` is a path graph — `d` disjoint directed paths, path `a` starting at
level `a`, each step of type `\` or `/`, the vertices at each level pairwise distinct (so the
paths tile the GT vertex set `V`). Entries `γ a b` with `b < a` are fixed to `0`. -/
def IsPathGraph {d : ℕ} (γ : Fin d → Fin d → ℕ) : Prop :=
  (∀ a b : Fin d, b < a → γ a b = 0) ∧
  (∀ a b : Fin d, a ≤ b → γ a b ≤ b.val) ∧
  (∀ a b : Fin d, ∀ h : b.val + 1 < d, a ≤ b →
    γ a (nextRow b h) = γ a b ∨ γ a (nextRow b h) = γ a b + 1) ∧
  (∀ a a' b : Fin d, a ≤ b → a' ≤ b → γ a b = γ a' b → a = a')

/-- The edge `⟨a, b⟩` of `γ` is of type `\` (the row is unchanged from level `b − 1` to `b`). -/
def IsBackslash {d : ℕ} (γ : Fin d → Fin d → ℕ) (e : Edge d) : Prop :=
  γ e.1.1 e.1.2 = γ e.1.1 e.prevLevel

/-- GT entry in row `r` (natural number) of level `b`, `0` outside the range. -/
def gtAt {d : ℕ} (w : Fin d → Fin d → ℤ) (r : ℕ) (b : Fin d) : ℤ :=
  if h : r < d then w ⟨r, h⟩ b else 0

/-- Eq. (S84): the signed edge variable `t'_{a,b} = w_{γ_{a,b−1}} − w_{γ_{a,b}}`. -/
def tSigned {d : ℕ} (γ : Fin d → Fin d → ℕ) (w : Fin d → Fin d → ℤ) (e : Edge d) : ℤ :=
  gtAt w (γ e.1.1 e.prevLevel) e.prevLevel - gtAt w (γ e.1.1 e.1.2) e.1.2

/-- Definition S4.2: the nonnegative edge variables `t_{a,b} = |t'_{a,b}|`. -/
def tVec {d : ℕ} (γ : Fin d → Fin d → ℕ) (w : Fin d → Fin d → ℤ) : Edge d → ℕ :=
  fun e => (tSigned γ w e).natAbs

/-- `‖t‖₁ = Σ_{a,b} t_{a,b}`. -/
def tNorm {d : ℕ} (t : Edge d → ℕ) : ℕ := ∑ e, t e

/-- Corollary S4.5's condition: the top-level vertices of the paths are ordered by decreasing
`q`: `(γ_{a,d})_1 < (γ_{b,d})_1 ⇔ q_a > q_b`. -/
def IsPathGraphOf {d : ℕ} (q : Fin d → ℝ) (γ : Fin d → Fin d → ℕ) : Prop :=
  IsPathGraph γ ∧ ∀ a a' b : Fin d, b.val + 1 = d → (γ a b < γ a' b ↔ q a' < q a)

/-- The path graph induced by a spectrum `q` with distinct entries (Corollary S4.5), chosen
when it exists (it exists and is unique by Corollary S4.5). -/
def pathGraphOf {d : ℕ} (q : Fin d → ℝ) : Fin d → Fin d → ℕ :=
  if h : ∃ γ, IsPathGraphOf q γ then h.choose else fun _ _ => 0

/-- The admissible domain `W_{[ς]} ⊆ ℤ_{≥0}^D` of the edge variables (Definition S4.2) for the
path graph of `q`. -/
def admissibleDomain {d : ℕ} (q : Fin d → ℝ) (ς : YD d) : Finset (Edge d → ℕ) :=
  (gtPatterns ς).image (tVec (pathGraphOf q))

/-- Eq. (S101): the edge ratio `r_{a,b} = q_a/q_b` if `q_a < q_b`, `q_b/q_a` if `q_b < q_a`. -/
def edgeRatio {d : ℕ} (q : Fin d → ℝ) (e : Edge d) : ℝ :=
  if q e.1.1 < q e.1.2 then q e.1.1 / q e.1.2 else q e.1.2 / q e.1.1

/-- `r := max_{a,b} r_{a,b}` (Theorem S4.6; `0` when there are no edges). -/
def rMax {d : ℕ} (q : Fin d → ℝ) : ℝ := ⨆ e : Edge d, edgeRatio q e

/-- Eqs. (S108), (S170): the product geometric law `G(r)` on `ℤ_{≥0}^D`:
`⟨f(t)⟩_{G(r)} = Π_{a,b}(1 − r_{a,b}) · Σ_t f(t) Π_{a,b} r_{a,b}^{t_{a,b}}`. -/
def geomAvg {d : ℕ} (q : Fin d → ℝ) (f : (Edge d → ℕ) → ℝ) : ℝ :=
  (∑' t : Edge d → ℕ, f t * ∏ e, edgeRatio q e ^ t e) * ∏ e, (1 - edgeRatio q e)

/-- The Weyl average of a function of the edge variables `t` (Eq. (S86)):
`⟨f(t)⟩_{W(q,[ς])}` with `t` the path-graph parametrization for the path graph of `q`. -/
def weylAvgT {d : ℕ} (q : Fin d → ℝ) (ς : YD d) (f : (Edge d → ℕ) → ℝ) : ℝ :=
  weylAvg ς q fun w => f (tVec (pathGraphOf q) w)

/-- The edge variable `t_{i,d}` of the edge `⟨i, d⟩` (0-based `(i, d − 1)`), for `i + 1 < d`
(`0` otherwise). -/
def tLast {d : ℕ} (t : Edge d → ℕ) (i : ℕ) : ℕ :=
  if h : i + 1 < d then t ⟨(⟨i, by omega⟩, ⟨d - 1, by omega⟩), by
    show i < d - 1
    omega⟩ else 0

end GeneralQPA


