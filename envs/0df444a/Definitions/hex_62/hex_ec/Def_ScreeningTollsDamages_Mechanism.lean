-- Prove2me | Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
-- name    : ScreeningTollsDamages_Mechanism
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:33.654267+00:00
-- url     : https://prove2.me/theorems/62ec74c3-c9d6-53b5-9685-770f87aa35b3
-- title:
--   Deterministic direct mechanisms, (IC), (IR), supply (S), feasibility and the objective (O)
-- statement:
--   Two goods $A, B$ with supplies $s_A, s_B$; a type is a value pair $(a,b)$. A deterministic direct mechanism $(c,x,y)$ assigns to every report a toll $c \in \mathbb R_+$, a quality $x \in [0,1]$ and a good $y \in \{\varnothing, A, B\}$. Type $(a,b)$ reporting $(a',b')$ gets $u_{a,b}(a',b') = x(a',b')\,a - c(a',b')$ if $y(a',b') = A$, $x(a',b')\,b - c(a',b')$ if $y(a',b') = B$, and $0$ at the outside option. On a type space $T$ (here $[0,1]^2$, or $[0,1/\underline r]^2$ in Section 7) the mechanism is **feasible** if it satisfies (IC) $u_{a,b}(a,b) \ge u_{a,b}(a',b')$ for all types, (IR) $u_{a,b}(a,b) \ge 0$, and (S) $\int 1\{y = A\}\,dF \le s_A$, $\int 1\{y = B\}\,dF \le s_B$. The designer's objective is $\int w\,[u_{a,b}(a,b) + \gamma c(a,b)]\,dF$: (O) for $w \equiv 1$, the transformed objective (19) for $w = \lambda$, $\gamma = 0$. A mechanism uses damages if some participating type gets $x < 1$. Also defined: optimality within a class of mechanisms, "the optimal mechanism uses damages" (some feasible mechanism strictly beats every undamaged feasible one), the nonatomic type distribution, and the standing supply assumption $s_A, s_B > 0$, $s_A + s_B \le 1$ of Section 5.
--
--   **Formalization Note** The toll and quality rules and the sets $\{y = A\}$, $\{y = B\}$ are measurable (so that (O) and (S) are defined); the toll of a non-participating type counts as $0$ (Appendix A, $\kappa(\varnothing) = 0$).
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Section 3, pp. 6-7; Section 5, p. 10

import Mathlib

open MeasureTheory

namespace ScreeningTollsDamages

/-- The two goods `A` and `B` (arXiv:2508.04456v6, Section 3, p. 6). The outside option `∅` is
`none : Option Good`. -/
inductive Good
  | A
  | B
  deriving DecidableEq

/-- The square `[0, L]²` of value pairs `(a, b)`. The baseline type space is `typeSquare 1`; the
transformed type space of Section 7 is `typeSquare (1 / r̲)`. -/
def typeSquare (L : ℝ) : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc 0 L

/-- A **deterministic direct mechanism** `(c, x, y)` (arXiv:2508.04456v6, Section 3, p. 7): a toll
rule `c`, a quality rule `x` and a good rule `y` with values in `{∅, A, B}` (`none` is `∅`).
A type is a value pair `(a, b)`. -/
structure Mechanism where
  /-- the toll `c(a, b)` -/
  toll : ℝ × ℝ → ℝ
  /-- the quality `x(a, b)` -/
  qual : ℝ × ℝ → ℝ
  /-- the good `y(a, b)` (`none` = non-participation) -/
  good : ℝ × ℝ → Option Good

namespace Mechanism

/-- The value of type `p = (a, b)` for good `g`: `a` for `A`, `b` for `B`. -/
def value (p : ℝ × ℝ) : Good → ℝ
  | Good.A => p.1
  | Good.B => p.2

/-- `u_{a,b}(a', b')`: the utility type `p = (a, b)` gets from reporting `q = (a', b')`
(p. 7): `x(q)·a − c(q)` if `y(q) = A`, `x(q)·b − c(q)` if `y(q) = B`, and `0` if `y(q) = ∅`. -/
def util (M : Mechanism) (p q : ℝ × ℝ) : ℝ :=
  match M.good q with
  | some g => M.qual q * value p g - M.toll q
  | none => 0

/-- The toll actually paid by type `q`: `c(q)` if it participates and `0` at the outside option
(the convention `κ(∅) = 0` of Appendix A, p. 35). -/
def paid (M : Mechanism) (q : ℝ × ℝ) : ℝ :=
  match M.good q with
  | some _ => M.toll q
  | none => 0

/-- Well-formedness on the type space `T`: tolls are in `ℝ₊` and qualities in `[0, 1]` at every
type (p. 7), and the rules are measurable so that the integrals in (O) and (S) are defined. -/
def WellFormed (T : Set (ℝ × ℝ)) (M : Mechanism) : Prop :=
  (∀ q ∈ T, 0 ≤ M.toll q ∧ 0 ≤ M.qual q ∧ M.qual q ≤ 1) ∧
    Measurable M.toll ∧ Measurable M.qual ∧
    MeasurableSet {q | M.good q = some Good.A} ∧ MeasurableSet {q | M.good q = some Good.B}

/-- **(IC)** (p. 7): for all types `p, q ∈ T`, `u_p(p) ≥ u_p(q)`. -/
def IsIC (T : Set (ℝ × ℝ)) (M : Mechanism) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, M.util p q ≤ M.util p p

/-- **(IR)** (p. 7): for every type `p ∈ T`, `u_p(p) ≥ 0`. -/
def IsIR (T : Set (ℝ × ℝ)) (M : Mechanism) : Prop :=
  ∀ p ∈ T, 0 ≤ M.util p p

/-- The mass `∫ 1{y(a,b) = g} dF(a, b)` of types in `T` allocated good `g`. -/
noncomputable def allocMass (μ : Measure (ℝ × ℝ)) (T : Set (ℝ × ℝ)) (M : Mechanism) (g : Good) :
    ENNReal :=
  μ {q | q ∈ T ∧ M.good q = some g}

/-- A mechanism is **feasible** (p. 7) if it is well formed and satisfies (IC), (IR) and the
supply constraints (S): `∫ 1{y = A} dF ≤ s_A`, `∫ 1{y = B} dF ≤ s_B`. -/
def Feasible (T : Set (ℝ × ℝ)) (μ : Measure (ℝ × ℝ)) (sA sB : ℝ) (M : Mechanism) : Prop :=
  M.WellFormed T ∧ M.IsIC T ∧ M.IsIR T ∧
    allocMass μ T M Good.A ≤ ENNReal.ofReal sA ∧ allocMass μ T M Good.B ≤ ENNReal.ofReal sB

/-- The designer's **objective** with welfare weight `w`:
`∫ w(a, b)·[u_{a,b}(a, b) + γ·c(a, b)] dF(a, b)`. With `w ≡ 1` this is (O) (p. 7); with
`w = λ` and `γ = 0` it is the transformed objective (19) (p. 28). -/
noncomputable def wObjective (μ : Measure (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (γ : ℝ) (M : Mechanism) : ℝ :=
  ∫ q, w q * (M.util q q + γ * M.paid q) ∂μ

/-- The mechanism **does not use damages** on `T`: every participating type gets quality `1`
(p. 7: "whenever `x < 1`, we say the good has been damaged"). -/
def NoDamage (T : Set (ℝ × ℝ)) (M : Mechanism) : Prop :=
  ∀ q ∈ T, M.good q ≠ none → M.qual q = 1

/-- The mechanism allocates positive masses of both goods. -/
def PosMasses (μ : Measure (ℝ × ℝ)) (T : Set (ℝ × ℝ)) (M : Mechanism) : Prop :=
  0 < allocMass μ T M Good.A ∧ 0 < allocMass μ T M Good.B

end Mechanism

open Mechanism

/-- `M` is **optimal within the class `P`**: it belongs to `P`, is feasible, and no feasible
mechanism of `P` has a strictly larger objective. -/
def IsOptimalIn (P : Mechanism → Prop) (T : Set (ℝ × ℝ)) (μ : Measure (ℝ × ℝ)) (sA sB : ℝ)
    (w : ℝ × ℝ → ℝ) (γ : ℝ) (M : Mechanism) : Prop :=
  P M ∧ M.Feasible T μ sA sB ∧
    ∀ M' : Mechanism, P M' → M'.Feasible T μ sA sB → wObjective μ w γ M' ≤ wObjective μ w γ M

/-- **The optimal mechanism uses damages**: some feasible mechanism has a strictly larger
objective than every feasible mechanism that does not use damages. -/
def DamagesOptimal (T : Set (ℝ × ℝ)) (μ : Measure (ℝ × ℝ)) (sA sB : ℝ) (w : ℝ × ℝ → ℝ)
    (γ : ℝ) : Prop :=
  ∃ M : Mechanism, M.Feasible T μ sA sB ∧
    ∀ M' : Mechanism, M'.Feasible T μ sA sB → NoDamage T M' →
      wObjective μ w γ M' < wObjective μ w γ M

/-- The type distribution `F` of the baseline model (p. 6): a nonatomic probability distribution
concentrated on the type space `T`. -/
def IsTypeDist (T : Set (ℝ × ℝ)) (μ : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ μ Tᶜ = 0 ∧ NullSingletonClass μ

/-- The standing supply assumption of the two-dimensional sections (p. 10):
`s_A, s_B > 0` and `s_A + s_B ≤ 1`. -/
def TwoDimSupply (sA sB : ℝ) : Prop :=
  0 < sA ∧ 0 < sB ∧ sA + sB ≤ 1

end ScreeningTollsDamages


