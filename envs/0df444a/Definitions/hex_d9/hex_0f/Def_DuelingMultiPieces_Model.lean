-- Prove2me | Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
-- name    : DuelingMultiPieces_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:29:41.435236+00:00
-- url     : https://prove2.me/theorems/d90f4d29-9e8e-5d7b-ae19-711dfec6580a
-- title:
--   Cake, value densities, the k-cut and measurable-cut games and Stackelberg values
-- statement:
--   The cake is $[0,1]$. For constants $0<\delta\le\Delta$, the density class $V(\delta,\Delta)$ (p. 2) consists of the functions $v$ integrable on $[0,1]$ with $\delta\le v(x)\le\Delta$ for $x\in[0,1]$ and $\int_0^1 v=1$; the value of a piece $S$ is $V(S)=\int_S v$.
--
--   1. A **game** is a type of Alice's actions together with the two pieces (bins $0$ and $1$, the paper's $Z_1,Z_2$) each action produces.
--   2. **k-cut game** (p. 8): an action is a cut vector $0\le x_1\le\dots\le x_k\le1$; with $x_0=0$, $x_{k+1}=1$, bin $0$ is $\bigcup_{i\text{ even}}[x_i,x_{i+1}]$ and bin $1$ is $\bigcup_{i\text{ odd}}[x_i,x_{i+1}]$, $i=0,\dots,k$ (the alternating partition).
--   3. **Measurable-cut game** (p. 3): an action is a Lebesgue-measurable set $S$; the bins are $S\cap[0,1]$ and $[0,1]\setminus S$.
--   4. **Stackelberg value** (p. 3): $u^*_A=\sup\{V_A(Z_j)\}$ over actions and bins $j$ such that Bob weakly prefers the other bin (Bob takes his preferred piece, ties broken in Alice's favour). $u^*_A(k)$ is the value in the k-cut game, $u^*_A(\infty)$ in the measurable-cut game. The set is nonempty for every input, and bounded by $1$ for densities.
--
--   **Formalization Note** The two bins of the alternating partition share finitely many endpoints, a null set (footnote 2, p. 8).
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Section 2 (pp. 2–3) and Section 5 (p. 8)

import Mathlib

namespace DuelingMultiPieces

/-!
# The cake, value densities, the k-cut and measurable-cut games, Stackelberg values

Brânzei and Phillips, *Dueling over Multiple Pieces of Dessert*, arXiv:2602.11486v1: the model
(pp. 2–3), the alternating partition (Section 5, p. 8) and the Stackelberg values `u*_A(k)`,
`u*_A(∞)` (p. 3).

**Formalization Note.**
* The cake is `[0,1] ⊆ ℝ`. A value density is a function `v : ℝ → ℝ`; only its values on `[0,1]`
  matter. `IsDensity δ Δ v` is the paper's class `V` for the constants `δ, Δ` (p. 2): `v` is
  integrable on `[0,1]`, `δ ≤ v x ≤ Δ` for every `x ∈ [0,1]`, and `∫₀¹ v = 1`.
* `pieceValue v S = ∫_S v` is `V_i(S)`. Pieces are Lebesgue-measurable subsets of `[0,1]`.
* A game (`CakeGame`) is a type of Alice's actions together with the two pieces (bins, indexed by
  `Fin 2`) each action produces. Bin `0` is the paper's `Z_1`, bin `1` is `Z_2`; `j.rev` is the
  other bin.
* k-cut game (p. 8): an action is a cut vector `0 ≤ x_1 ≤ … ≤ x_k ≤ 1` (`CutVec k`, a monotone
  `Fin k → ℝ` with values in `[0,1]`), producing the alternating partition: with `x_0 = 0`,
  `x_{k+1} = 1`, bin `0` is the union of `[x_i, x_{i+1}]` for even `i ∈ {0,…,k}` and bin `1` the
  union for odd `i`. The paper notes (p. 8) that this is without loss of generality for "k cuts
  and any grouping of the intervals into two pieces" (fewer cuts by repeating points). The two
  bins overlap only at finitely many points, a null set (footnote 2, p. 8).
* Measurable-cut game (p. 3): an action is a Lebesgue-measurable set `S ⊆ ℝ`
  (`NullMeasurableSet S` for Lebesgue measure), producing bins `S ∩ [0,1]` and `[0,1] \ S`.
* `stackValue G vA vB` is Alice's Stackelberg value (p. 3): the supremum of `V_A(Z_j)` over all
  actions and bins `j` such that Bob weakly prefers the other bin `Z_{j.rev}` (Bob picks his
  preferred piece, ties broken in Alice's favour). `u*_A(k) = stackValue (kCutGame k)`,
  `u*_A(∞) = stackValue measCutGame`. The set is nonempty for every input (for every action one
  of the two bins is weakly preferred by Bob) and, for densities, bounded above by `1`.
-/

open MeasureTheory Set

/-- The paper's density class `V` for constants `δ, Δ` (p. 2): integrable on the cake `[0,1]`,
`δ ≤ v ≤ Δ` on `[0,1]`, normalized to total value `1`. -/
def IsDensity (δ Δ : ℝ) (v : ℝ → ℝ) : Prop :=
  IntegrableOn v (Icc (0 : ℝ) 1) ∧ (∀ x ∈ Icc (0 : ℝ) 1, δ ≤ v x ∧ v x ≤ Δ) ∧
    ∫ x in Icc (0 : ℝ) 1, v x = 1

/-- The value `V(S) = ∫_S v` of a piece `S` under the density `v`. -/
noncomputable def pieceValue (v : ℝ → ℝ) (S : Set ℝ) : ℝ :=
  ∫ x in S, v x

/-- A one-shot cake-division game between Alice (who proposes) and Bob (who picks a bin):
Alice's actions and the two bins (`Fin 2`) each action produces. -/
structure CakeGame where
  /-- Alice's actions. -/
  Act : Type
  /-- The two pieces (bins `0` and `1`) of the partition an action produces. -/
  pieces : Act → Fin 2 → Set ℝ

/-- Cut vectors `0 ≤ x_1 ≤ … ≤ x_k ≤ 1` (p. 8). -/
def CutVec (k : ℕ) : Type :=
  {x : Fin k → ℝ // Monotone x ∧ ∀ i, x i ∈ Icc (0 : ℝ) 1}

/-- The extended cut sequence `x_0 = 0, x_1, …, x_k, x_{k+1} = 1` (p. 8), indexed by `ℕ`
(indices above `k + 1` also give `1`). -/
noncomputable def cutPt {k : ℕ} (x : Fin k → ℝ) (i : ℕ) : ℝ :=
  if h0 : i = 0 then 0 else if h : i ≤ k then x ⟨i - 1, by omega⟩ else 1

/-- The alternating partition of a cut vector (p. 8): bin `j` is the union of the intervals
`[x_i, x_{i+1}]`, `i ∈ {0,…,k}`, with `i ≡ j (mod 2)`. Bin `0` is the paper's `Z_1`. -/
def altPiece {k : ℕ} (x : Fin k → ℝ) (j : Fin 2) : Set ℝ :=
  ⋃ (i : ℕ) (_ : i ≤ k) (_ : i % 2 = (j : ℕ)), Icc (cutPt x i) (cutPt x (i + 1))

/-- The k-cut game: actions are cut vectors, pieces the alternating partition. -/
def kCutGame (k : ℕ) : CakeGame where
  Act := CutVec k
  pieces := fun x j => altPiece x.1 j

/-- The measurable-cut game: actions are Lebesgue-measurable sets `S`, bins `S ∩ [0,1]` and
`[0,1] \ S`. -/
def measCutGame : CakeGame where
  Act := {S : Set ℝ // NullMeasurableSet S volume}
  pieces := fun S j => if j = 0 then S.1 ∩ Icc (0 : ℝ) 1 else Icc (0 : ℝ) 1 \ S.1

/-- Alice's Stackelberg value in the game `G` (p. 3): the supremum of `V_A(Z_j)` over actions and
bins `j` such that Bob weakly prefers the other bin (ties broken in Alice's favour). -/
noncomputable def stackValue (G : CakeGame) (vA vB : ℝ → ℝ) : ℝ :=
  sSup {u : ℝ | ∃ (a : G.Act) (j : Fin 2),
    pieceValue vB (G.pieces a j) ≤ pieceValue vB (G.pieces a j.rev) ∧
      u = pieceValue vA (G.pieces a j)}

end DuelingMultiPieces


