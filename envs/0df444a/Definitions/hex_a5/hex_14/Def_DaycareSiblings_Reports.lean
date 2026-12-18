-- Prove2me | Definitions.hex_a5.hex_14.Def_DaycareSiblings_Reports
-- name    : DaycareSiblings_Reports
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:36.244399+00:00
-- url     : https://prove2.me/theorems/a514ef60-97a5-57b1-8ad9-b3da579f0ad4
-- title:
--   Rank-ordered lists, processing rules, and Assumptions 2 and 3
-- statement:
--   A **rank-ordered list** (ROL) is a list of distinct licensed facilities of length at most ten. $d\succ_L d'$ means that $L$ ranks $d$ above $d'$. A **processing rule** is $m_f\in\{\text{joint},\text{split}\}\times\{\text{full},\text{partial}\}$, and $j_f=\mathbb 1\{m_f\in\{(\text{joint},\text{full}),(\text{joint},\text{partial})\}\}$.
--
--   - **Assumption 2** (two-child family, ROLs $L_c,L_{c'}$, tuple utilities $u_{f,(d,d')}$, $u_{f,(\emptyset,\emptyset)}\equiv u_{f,(\bar D(c),\bar D(c'))}$): for facilities $d\ne d'$ with $d\in L_c$ and $d,d'\in L_{c'}$, $j_f=1\Rightarrow u_{f,(\emptyset,\emptyset)}\ge u_{f,(d,d')}$ and $j_f=0\Rightarrow u_{f,(d,d')}\ge u_{f,(\emptyset,\emptyset)}$.
--   - **Assumption 3** (one child $c$): for facilities $d,d'$ on $L_c$, $d\succ_{L_c}d'\Rightarrow u_{c,d}-\kappa d_{f,d}\ge u_{c,d'}-\kappa d_{f,d'}$.
--
--   **Formalization Note.** The processing-rule types carry the discrete σ-algebra. In Assumption 2, child $c$ receives $d$ and child $c'$ receives $d'$.
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Section 5.2, Assumption 2 and Assumption 3, p. 16, 20, 22

import Mathlib

/-!
# Reports: rank-ordered lists, processing rules, Assumptions 2 and 3

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Section 5.2 (p. 16), Section 6.2 (p. 20,
Assumption 2), Section 6.3 (p. 22, Assumption 3) and Appendix A (pp. 37–38).
-/

namespace DaycareSiblings

/-- The joint/split dimension of a sibling-processing rule. -/
inductive JointSplit
  | joint
  | split
  deriving DecidableEq, Repr

/-- The full/partial dimension of a sibling-processing rule. -/
inductive FullPartial
  | full
  | «partial»
  deriving DecidableEq, Repr

/-- The discrete σ-algebra on `JointSplit`. -/
instance : MeasurableSpace JointSplit := ⊤

/-- The discrete σ-algebra on `FullPartial`. -/
instance : MeasurableSpace FullPartial := ⊤

/-- A **sibling-processing rule** `m_f ∈ {joint, split} × {full, partial}` (p. 16). -/
abbrev ProcessingRule := JointSplit × FullPartial

/-- `j_f = 𝕀{m_f ∈ {(joint, full), (joint, partial)}}` (p. 16). -/
def jointIndicator (m : ProcessingRule) : ℕ := if m.1 = JointSplit.joint then 1 else 0

/-- A **rank-ordered list** (ROL) `L_c = (l_c^1, …, l_c^{K_c})` (p. 16; Appendix A, p. 38): a list of
distinct licensed facilities of length at most ten. -/
def IsROL {D : Type*} (licensed : Set D) (L : List D) : Prop :=
  L.Nodup ∧ (∀ d ∈ L, d ∈ licensed) ∧ L.length ≤ 10

/-- `d ≻_{L} d′`: the list `L` ranks `d` above `d′` (both appear on `L`, `d` at an earlier
position) (p. 22). -/
def RankedAbove {D : Type*} (L : List D) (d d' : D) : Prop :=
  ∃ i j : ℕ, i < j ∧ L[i]? = some d ∧ L[j]? = some d'

/-- **Assumption 2** (sibling-processing-rule preservation, p. 20) for a two-child family with
children `c` (ROL `L₁`) and `c′` (ROL `L₂`), tuple utilities `u : D × D → ℝ` (`u (d, d′) = u_{f,(d,d′)}`,
child `c` at `d`, child `c′` at `d′`) and outside option `cur = (D̄(c), D̄(c′))`, so that
`u_{f,(∅,∅)} ≡ u cur`: for facilities `d ≠ d′` with `d ∈ L_c` and `d, d′ ∈ L_{c′}`,
`j_f = 1 ⟹ u_{f,(∅,∅)} ≥ u_{f,(d,d′)}` and `j_f = 0 ⟹ u_{f,(d,d′)} ≥ u_{f,(∅,∅)}`. -/
def Assumption2 {D : Type*} (u : D × D → ℝ) (cur : D × D) (L₁ L₂ : List D)
    (m : ProcessingRule) : Prop :=
  ∀ d d' : D, d ≠ d' → d ∈ L₁ → d ∈ L₂ → d' ∈ L₂ →
    (jointIndicator m = 1 → u (d, d') ≤ u cur) ∧ (jointIndicator m = 0 → u cur ≤ u (d, d'))

/-- **Assumption 3** (child-level ROL-order preservation, p. 22) for one child with ROL `L` and
child-level comparison term `w d = u_{c,d} − κ d_{f,d}`: for any facilities `d, d′` on the ROL,
`d ≻_{L_c} d′ ⟹ u_{c,d} − κ d_{f,d} ≥ u_{c,d′} − κ d_{f,d′}`. -/
def Assumption3 {D : Type*} (w : D → ℝ) (L : List D) : Prop :=
  ∀ d d' : D, RankedAbove L d d' → w d' ≤ w d

end DaycareSiblings


