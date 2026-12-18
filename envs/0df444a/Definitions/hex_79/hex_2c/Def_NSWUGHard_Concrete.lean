-- Prove2me | Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete
-- name    : NSWUGHard_Concrete
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T04:50:47.049513+00:00
-- url     : https://prove2.me/theorems/792cbb00-489e-5982-9a61-9e322490e346
-- title:
--   Concrete (numbered) reduction instances of Theorems 4.1, 1.2, 1.3
-- statement:
--   Concrete versions of the reduction instance of the proof of Theorem 4.1 (arXiv:2605.27098v2, Section 4.1, p. 14), with agents and goods numbered so that the instance is an additive instance with data in $\mathbb Q$.
--
--   Given a unique games instance $L=(A\cup B,E,\Pi,[R])$ and rationals $\varepsilon,\delta$:
--
--   1. Agents are the pairs $(a,x)\in A\times\{0,1,2\}^R$; agent number $r+3^R a$ is $(a,x)$ with $x$ the base-3 digits of $r$.
--   2. Goods are listed as: small goods $(b,(a^1,x^1),\dots,(a^4,x^4))$ with $a^j\in\mathrm{Nbd}(b)$ (ordered by $b$, then the neighbour tuple, then the point tuple), then the $2\cdot3^{R-1}$ large goods of each $a$, then $\lfloor\delta|A|\rfloor 3^{R-1}$ dummy goods.
--   3. Values are those of the paper: a small good is worth $q(\cdot)=p_\varepsilon(x^1\circ\pi_{b,a^1},\dots,x^4\circ\pi_{b,a^4})/(|B|\delta_B^4)$ to its agents, a large good of $a$ is worth the large value to the agents $(a,x)$, a dummy good is worth $(1-\varepsilon)/(|A|3^{R-1})$ to everyone.
--
--   The Family 2 instance (large value $1/\varepsilon$, groups = left nodes) is `cF2`; `cBudget` adds budgets $3(1-\varepsilon)/n$ (Theorem 1.2, p. 20); `cGap` uses large value $(32/27)/(|A|3^R)$, size $1$ for large goods, size $1/(m+1)$ for all other goods and capacity $1$ (Theorem 1.3, p. 21). `fam2YesProp` and `fam2NoProp` are the YES and NO conditions of Theorem 4.1 for a single instance.
-- source:
--   arXiv:2605.27098v2, Section 4.1 (proof of Theorem 4.1), p. 14; proofs of Theorems 1.2 (p. 20) and 1.3 (p. 21)

import Mathlib
import Definitions.hex_aa.hex_09.Def_NSWUGHard_Family2
import Definitions.hex_ae.hex_83.Def_NSWUGHard_Reduction

noncomputable section
open Classical

namespace NSWUGHard

/-! ### Rational versions of the dictator-test distribution -/

/-- `η` with rational values. -/
def etaRat (w : Fin 4 → Fin 3) : ℚ :=
  if w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1 then 1 / 9 else 0

/-- `η'_ε = (1 − ε)η + εμ` with rational values. -/
def etaPrimeRat (ε : ℚ) (w : Fin 4 → Fin 3) : ℚ := (1 - ε) * etaRat w + ε * (1 / 81)

/-- `p_ε` with rational values. -/
def pEpsRat (R : ℕ) (ε : ℚ) (x : Fin 4 → Fin R → Fin 3) : ℚ :=
  ∏ i : Fin R, etaPrimeRat ε (fun t => x t i)

namespace UGInstance

variable (L : UGInstance)

/-- The small-good value `q(…)` of the reduction, with rational values. -/
def smallValueRat (ε : ℚ) (s : L.SmallGood) : ℚ :=
  pEpsRat L.R ε (fun j => (s.1.2 j).2 ∘ ⇑(L.perm ((s.1.2 j).1, s.1.1))⁻¹) /
    ((L.nB : ℚ) * (L.degB s.1.1 : ℚ) ^ 4)

/-- The valuations of the reduction instance with rational values (same cases as `redVal`). -/
def redValRat (ε δ largeVal : ℚ) (u : L.RAgent) : L.RGood (δ : ℝ) → ℚ
  | Sum.inl s => if ∃ j, s.1.2 j = u then L.smallValueRat ε s else 0
  | Sum.inr (Sum.inl g) => if g.1 = u.1 then largeVal else 0
  | Sum.inr (Sum.inr _) => (1 - ε) / ((L.nA : ℚ) * 3 ^ (L.R - 1))

/-- Concrete numbering of the agents: index `i = r + 3^R·a` is the agent `(a, x)` where `x` has
base-3 digits `r` (least significant first). -/
def agentOf (i : Fin (L.nA * 3 ^ L.R)) : L.RAgent :=
  ((finProdFinEquiv.symm i).1, finFunctionFinEquiv.symm (finProdFinEquiv.symm i).2)

/-- The neighbours of a right node, in increasing order. -/
def nbrList (b : Fin L.nB) : List (Fin L.nA) := (List.finRange L.nA).filter (fun a => (a, b) ∈ L.E)

/-- All 4-tuples of elements of a list, in lexicographic order. -/
def tup4 {α : Type} (l : List α) : List (Fin 4 → α) :=
  l.flatMap fun a0 => l.flatMap fun a1 => l.flatMap fun a2 => l.map fun a3 => ![a0, a1, a2, a3]

/-- All points of `{0,1,2}^R`, in the order of their base-3 index. -/
def cubeList (R : ℕ) : List (Fin R → Fin 3) := (List.finRange (3 ^ R)).map finFunctionFinEquiv.symm

/-- The small goods, in the order: `b`, then the neighbour tuple `(a¹,…,a⁴)`, then `(x¹,…,x⁴)`. -/
def smallList : List L.SmallGood :=
  (List.finRange L.nB).flatMap fun b => (tup4 (L.nbrList b)).flatMap fun as =>
    (tup4 (cubeList L.R)).filterMap fun xs =>
      if h : ∀ j, (as j, b) ∈ L.E then some ⟨(b, fun j => (as j, xs j)), h⟩ else none

/-- The large goods, `a` major. -/
def largeList : List L.LargeGood :=
  (List.finRange L.nA).flatMap fun a => (List.finRange (2 * 3 ^ (L.R - 1))).map fun k => (a, k)

/-- All goods: small goods, then large goods, then dummy goods. -/
def goodList (δ : ℝ) : List (L.RGood δ) :=
  L.smallList.map Sum.inl ++ L.largeList.map (fun g => Sum.inr (Sum.inl g)) ++
    (List.finRange (⌊δ * (L.nA : ℝ)⌋₊ * 3 ^ (L.R - 1))).map (fun g => Sum.inr (Sum.inr g))

/-- The concrete Family 2 instance produced by the reduction of Theorem 4.1 (large goods valued
`1/ε`), with agents numbered by `agentOf` and goods listed by `goodList`; the groups are the left
nodes `a`. -/
def cF2 (ε δ : ℚ) : Family2Instance where
  inst :=
    { n := L.nA * 3 ^ L.R
      m := (L.goodList (δ : ℝ)).length
      val := fun i g => L.redValRat ε δ (1 / ε) (L.agentOf i) ((L.goodList (δ : ℝ)).get g) }
  k := L.nA
  group := fun i => (L.agentOf i).1
  large := fun g =>
    match (L.goodList (δ : ℝ)).get g with
    | Sum.inr (Sum.inl lg) => some lg.1
    | _ => none

/-- The budgeted instance of Theorem 1.2: the Family 2 instance with every budget `3(1 − ε)/n`. -/
def cBudget (ε δ : ℚ) : BudgetInstance where
  toAddInstance := (L.cF2 ε δ).inst
  budget := fun _ => 3 * (1 - ε) / ((L.nA : ℚ) * 3 ^ L.R)

/-- The GAP instance of Theorem 1.3: large goods valued `(32/27)/(|A|3^R)` and of size `1`, every
other good of size `1/(m+1)`, all capacities `1`. -/
def cGap (ε δ : ℚ) : GapInstance where
  n := L.nA * 3 ^ L.R
  m := (L.goodList (δ : ℝ)).length
  val := fun i g =>
    L.redValRat ε δ ((32 / 27) / ((L.nA : ℚ) * 3 ^ L.R)) (L.agentOf i) ((L.goodList (δ : ℝ)).get g)
  size := fun g =>
    match (L.goodList (δ : ℝ)).get g with
    | Sum.inr (Sum.inl _) => 1
    | _ => 1 / (((L.goodList (δ : ℝ)).length : ℚ) + 1)
  cap := fun _ => 1

end UGInstance

open Family2Instance

/-- The YES condition of Theorem 4.1 for a single instance (`fam2Yes ε` is the set of encodings of
such instances). -/
def fam2YesProp (ε : ℚ) (I : Family2Instance) : Prop :=
  IsFamily2 ε I ∧ ∃ X : Allocation (Fin I.inst.n) (Fin I.inst.m),
    3 * (valuedLargeRecipients ε I X).card = 2 * I.inst.n ∧
    ∀ u, u ∉ valuedLargeRecipients ε I X →
      (3 / (I.inst.n : ℝ)) * (1 - (ε : ℝ)) ≤ bundleValue I.inst.realVal X u

/-- The NO condition of Theorem 4.1 for a single instance. -/
def fam2NoProp (ε : ℚ) (I : Family2Instance) : Prop :=
  IsFamily2 ε I ∧ ∀ X : Allocation (Fin I.inst.n) (Fin I.inst.m),
    3 * (valuedLargeRecipients ε I X).card = 2 * I.inst.n →
    ∑ u ∈ Finset.univ.filter (fun u => u ∉ valuedLargeRecipients ε I X),
        bundleValue I.inst.realVal X u ≤ 65 / 81 + 3 * (ε : ℝ)

end NSWUGHard


