-- Prove2me | Definitions.hex_26.hex_4a.Def_NSWUGHard_Approx
-- name    : NSWUGHard_Approx
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:37.923766+00:00
-- url     : https://prove2.me/theorems/264ab9c3-4450-5daf-aa09-aebae3e11321
-- title:
--   Rational additive instances, gap problems, and NP-hardness of approximation
-- statement:
--   An additive instance has $n$ agents, $m$ goods and rational values $v_i(g)$; a budgeted instance adds rational budgets $b_i$, a GAP instance adds rational sizes $s_g$ and capacities $c_i$. All data are required nonnegative, and instances are encoded in binary (the counts, then the rationals in a fixed order). Since there are finitely many allocations, $\mathrm{OPT}\ge c$ means some (feasible) allocation reaches $c$, and $\mathrm{OPT}\le s$ means every (feasible) allocation stays at most $s$.
--
--   "NP-hard to approximate by a factor better than $\alpha$" (Section 2.3: an $\alpha$-approximation reaches at least $\mathrm{OPT}/\alpha$) is formalized as NP-hardness of a gap problem whose thresholds have ratio at least $\alpha$:
--   - Max Nash welfare: there are constants $C,S$ with $S>0$, $C\ge\alpha S$, such that distinguishing $\mathrm{OPT}_{\mathrm{NSW}}\ge C\,n^{-1/3}$ from $\mathrm{OPT}_{\mathrm{NSW}}\le S\,n^{-1/3}$ is NP-hard ($n$ the number of agents);
--   - Max budgeted allocation: constants $c\ge\alpha s>0$ with $\mathrm{OPT}_{\mathrm{USW}_b}\ge c$ versus $\le s$ NP-hard;
--   - Max GAP: constants $c\ge\alpha s>0$ with $\max_{X\text{ feasible}}\mathrm{USW}(X)\ge c$ versus $\le s$ NP-hard.
--
--   An algorithm with approximation ratio $\alpha'<\alpha$ would decide each of these problems, since its value exceeds $s$ (resp. $S n^{-1/3}$) exactly on YES instances.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Section 2.3, p. 8 (PDF 8); proofs of Theorems 1.1-1.3, pp. 19-23 (PDF 19-23)

import Mathlib
import Definitions.hex_7a.hex_4d.Def_NSWUGHard_Objectives
import Definitions.hex_24.hex_48.Def_NSWUGHard_Complexity

noncomputable section
open Classical

namespace NSWUGHard

/-- An **additive indivisible-goods instance** with rational data (arXiv:2605.27098v2,
Section 2.2, p. 7): `n` agents `Fin n`, `m` goods `Fin m`, and `val i g ∈ ℚ` the value of agent
`i` for good `g`. -/
structure AddInstance where
  n : ℕ
  m : ℕ
  val : Fin n → Fin m → ℚ

/-- A budgeted-allocation instance: an additive instance with a budget `b_i` per agent. -/
structure BudgetInstance extends AddInstance where
  budget : Fin n → ℚ

/-- A GAP instance: an additive instance with a size `s_g` per good and a capacity `c_i` per
agent. -/
structure GapInstance extends AddInstance where
  size : Fin m → ℚ
  cap : Fin n → ℚ

namespace AddInstance

/-- Valuations are nonnegative (`v_i : 2^G → ℝ_{≥0}`, p. 3). -/
def Nonneg (I : AddInstance) : Prop := ∀ i g, 0 ≤ I.val i g

/-- The values as reals. -/
def realVal (I : AddInstance) : Fin I.n → Fin I.m → ℝ := fun i g => (I.val i g : ℝ)

/-- Binary encoding: `n`, `m`, then the `n·m` values row by row (uniquely decodable). -/
def enc (I : AddInstance) : List Bool :=
  encNat I.n ++ encNat I.m ++
    (List.finRange I.n).flatMap (fun i => (List.finRange I.m).flatMap (fun g => encRat (I.val i g)))

end AddInstance

/-- Budgeted instance: nonnegative values and budgets. -/
def BudgetInstance.Nonneg (I : BudgetInstance) : Prop :=
  I.toAddInstance.Nonneg ∧ ∀ i, 0 ≤ I.budget i

/-- Binary encoding of a budgeted instance: the additive instance, then the budgets. -/
def BudgetInstance.enc (I : BudgetInstance) : List Bool :=
  I.toAddInstance.enc ++ (List.finRange I.n).flatMap (fun i => encRat (I.budget i))

/-- GAP instance: nonnegative values, sizes and capacities. -/
def GapInstance.Nonneg (I : GapInstance) : Prop :=
  I.toAddInstance.Nonneg ∧ (∀ g, 0 ≤ I.size g) ∧ ∀ i, 0 ≤ I.cap i

/-- Binary encoding of a GAP instance: the additive instance, the sizes, the capacities. -/
def GapInstance.enc (I : GapInstance) : List Bool :=
  I.toAddInstance.enc ++ (List.finRange I.m).flatMap (fun g => encRat (I.size g)) ++
    (List.finRange I.n).flatMap (fun i => encRat (I.cap i))

/-! ### Gap problems ("OPT ≥ c" versus "OPT ≤ s"); OPT is a maximum over the finitely many
allocations, so `OPT ≥ c ↔ ∃ X, obj X ≥ c` and `OPT ≤ s ↔ ∀ X, obj X ≤ s`. -/

/-- Max Nash welfare, YES side: encodings of nonnegative instances with `OPT_NSW ≥ c(n)`. -/
def nswGapYes (c : ℕ → ℝ) : Set (List Bool) :=
  {w | ∃ I : AddInstance, I.Nonneg ∧ w = I.enc ∧
    ∃ X : Allocation (Fin I.n) (Fin I.m), c I.n ≤ nashWelfare I.realVal X}

/-- Max Nash welfare, NO side: encodings of nonnegative instances with `OPT_NSW ≤ s(n)`. -/
def nswGapNo (s : ℕ → ℝ) : Set (List Bool) :=
  {w | ∃ I : AddInstance, I.Nonneg ∧ w = I.enc ∧
    ∀ X : Allocation (Fin I.n) (Fin I.m), nashWelfare I.realVal X ≤ s I.n}

/-- Max budgeted allocation, YES side: `OPT_{USW_b} ≥ c`. -/
def budgetGapYes (c : ℝ) : Set (List Bool) :=
  {w | ∃ I : BudgetInstance, I.Nonneg ∧ w = I.enc ∧
    ∃ X : Allocation (Fin I.n) (Fin I.m),
      c ≤ budgetedWelfare I.realVal (fun i => (I.budget i : ℝ)) X}

/-- Max budgeted allocation, NO side: `OPT_{USW_b} ≤ s`. -/
def budgetGapNo (s : ℝ) : Set (List Bool) :=
  {w | ∃ I : BudgetInstance, I.Nonneg ∧ w = I.enc ∧
    ∀ X : Allocation (Fin I.n) (Fin I.m),
      budgetedWelfare I.realVal (fun i => (I.budget i : ℝ)) X ≤ s}

/-- Max GAP, YES side: some feasible allocation has `USW ≥ c`. -/
def gapGapYes (c : ℝ) : Set (List Bool) :=
  {w | ∃ I : GapInstance, I.Nonneg ∧ w = I.enc ∧
    ∃ X : Allocation (Fin I.n) (Fin I.m),
      GapFeasible (fun g => (I.size g : ℝ)) (fun i => (I.cap i : ℝ)) X ∧
      c ≤ utilitarianWelfare I.realVal X}

/-- Max GAP, NO side: every feasible allocation has `USW ≤ s`. -/
def gapGapNo (s : ℝ) : Set (List Bool) :=
  {w | ∃ I : GapInstance, I.Nonneg ∧ w = I.enc ∧
    ∀ X : Allocation (Fin I.n) (Fin I.m),
      GapFeasible (fun g => (I.size g : ℝ)) (fun i => (I.cap i : ℝ)) X →
      utilitarianWelfare I.realVal X ≤ s}

/-! ### "NP-hard to approximate by a factor better than `α`" (Section 2.3, p. 8; proofs of
Theorems 1.1-1.3, pp. 19-23): NP-hardness of a gap problem whose thresholds have ratio at least
`α`. An algorithm with ratio `α' < α` would decide it, since its value exceeds `s` exactly on
YES instances. -/

/-- Max Nash welfare is NP-hard to approximate within `α`: there are constants `C, S` with
`S > 0` and `C ≥ α·S` such that distinguishing `OPT_NSW ≥ C·n^{-1/3}` from
`OPT_NSW ≤ S·n^{-1/3}` (`n` the number of agents) is NP-hard. The thresholds are explicit
functions of `n`, so they are computable in polynomial time. -/
def NSWHardToApprox (α : ℝ) : Prop :=
  ∃ C S : ℝ, 0 < S ∧ α * S ≤ C ∧
    PromiseNPHard (nswGapYes fun n => C * (n : ℝ) ^ (-(1 / 3 : ℝ)))
      (nswGapNo fun n => S * (n : ℝ) ^ (-(1 / 3 : ℝ)))

/-- Max budgeted allocation is NP-hard to approximate within `α`: constants `c ≥ α·s > 0` such
that distinguishing `OPT ≥ c` from `OPT ≤ s` is NP-hard. -/
def BudgetHardToApprox (α : ℝ) : Prop :=
  ∃ c s : ℝ, 0 < s ∧ α * s ≤ c ∧ PromiseNPHard (budgetGapYes c) (budgetGapNo s)

/-- Max GAP is NP-hard to approximate within `α`: constants `c ≥ α·s > 0` such that
distinguishing `OPT ≥ c` from `OPT ≤ s` (over feasible allocations) is NP-hard. -/
def GAPHardToApprox (α : ℝ) : Prop :=
  ∃ c s : ℝ, 0 < s ∧ α * s ≤ c ∧ PromiseNPHard (gapGapYes c) (gapGapNo s)

end NSWUGHard


