-- Prove2me | Definitions.hex_28.hex_c9.Def_RobustRegulation_Core
-- name    : RobustRegulation_Core
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:44.302125+00:00
-- url     : https://prove2.me/theorems/28c922d9-0835-5848-9864-ec9dfe2bd7c2
-- title:
--   Sections 2–4 and Supplemental Appendices A–C — robust-regulation models and optimality predicates
-- statement:
--   This definition bundle formalizes the paper's complete model layer. A type environment has a positive finite dimension, a nondegenerate compact product rectangle in $\mathbb R^d$, and a probability law with a density that is strictly positive on and supported by that rectangle. The main model records $A>0$, $c>0$, the continuity, twice differentiability, positive marginal utility, negative second derivative, and strict increasing-differences assumptions on $u$, together with the uniquely defined linear-price demand $D(p,\theta)$.
--
--   A full direct mechanism maps reports $(\theta,\xi)$ to quantities and payments and satisfies the paper's (IC) inequality against every report. A reduced allocation is implementable only when it is the $F$-a.e. measurable, $F$-almost-everywhere, $\xi$-independent representative of such a mechanism. The classes $\mathcal M_0,\mathcal M_+,\mathcal M_-$ contain measurable nonnegative integrable conditional means with mean $\mu$; the latter two impose the covariance inequality against every bounded measurable coordinatewise nondecreasing test function. Robust optimality compares an allocation with the entire implementable class, and uniqueness is modulo $F$-almost-everywhere equality.
--
--   The bundle also defines the negative-externality objective; the unit-demand, revenue-concerns, and bounded-support extensions; the lower-support limiting problem; the regulatory-uncertainty model (a nonnegative cost, measurable in the state and differentiable in the quantity on $[0,A]$, with $C_q>0$, $C_{qq}>0$, $C_{q\theta}>0$ and integrable $C(A,\cdot)$) and extended-real payment schedules; and the costly-screening model with nonnegative waiting times and its capacity constraint. Infima are represented by their greatest-lower-bound property rather than by Lean's total `sInf`, so empty or unbounded sets cannot acquire a default real value. Every expectation involving a conditional mean requires integrability.
-- source:
--   Kang, Prices vs. Quantities: Robust Regulation, arXiv:2603.15832v2, Sections 2–4, printed pp. 6–24 (PDF pp. 7–25), and Supplemental Appendices A–C, PDF pp. 40–51

import Mathlib

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace RobustRegulation

/-! Source model for Zi Yang Kang, "Prices vs. Quantities: Robust Regulation",
arXiv:2603.15832v2, Sections 2--4 and Supplemental Appendices A--C. -/

abbrev TypeVector (d : ℕ) := Fin d → ℝ

/-- The compact product rectangle `∏ i, [lower i, upper i]`. -/
def productRectangle {d : ℕ} (lower upper : TypeVector d) : Set (TypeVector d) :=
  Set.Icc lower upper

/-- A probability law has a density which is strictly positive on, and supported by, `S`.
This records the paper's positive-density convention without replacing it by finite support. -/
def HasPositiveDensityOn {α : Type} [MeasureSpace α]
    (F : Measure α) (S : Set α) : Prop :=
  ∃ f : α → ℝ,
    Measurable f ∧
    (∀ x, 0 ≤ f x) ∧
    (∀ x ∈ S, 0 < f x) ∧
    (∀ x ∉ S, f x = 0) ∧
    F = Measure.withDensity volume (fun x => ENNReal.ofReal (f x))

/-- The paper's finite-dimensional type rectangle and its positive-density probability law. -/
structure TypeEnvironment where
  d : ℕ
  positive_dimension : 0 < d
  lower : TypeVector d
  upper : TypeVector d
  nondegenerate : ∀ i, lower i < upper i
  F : Measure (TypeVector d)
  probability : IsProbabilityMeasure F
  positive_density : HasPositiveDensityOn F (productRectangle lower upper)

namespace TypeEnvironment

def Θ (E : TypeEnvironment) : Set (TypeVector E.d) :=
  productRectangle E.lower E.upper

def Nondecreasing (E : TypeEnvironment) (f : TypeVector E.d → ℝ) : Prop :=
  MonotoneOn f E.Θ

def Bounded (E : TypeEnvironment) (f : TypeVector E.d → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ θ ∈ E.Θ, |f θ| ≤ K

def AEEq (E : TypeEnvironment) (f g : TypeVector E.d → ℝ) : Prop :=
  f =ᵐ[E.F] g

end TypeEnvironment

/-- Main positive/negative-externality demand model, including every standing assumption of
Section 2.1. `demand` is constrained to be the unique maximizer defining `D(p,θ)`. -/
structure MainModel where
  env : TypeEnvironment
  A : ℝ
  A_pos : 0 < A
  c : ℝ
  c_pos : 0 < c
  u : ℝ → TypeVector env.d → ℝ
  joint_continuous :
    ContinuousOn (Function.uncurry u) (Set.Icc (0 : ℝ) A ×ˢ env.Θ)
  quantity_twice_contDiff :
    ∀ θ ∈ env.Θ, ContDiffOn ℝ 2 (fun q => u q θ) (Set.Icc (0 : ℝ) A)
  marginal_utility_pos :
    ∀ q ∈ Set.Ioo (0 : ℝ) A, ∀ θ ∈ env.Θ, 0 < deriv (fun x => u x θ) q
  second_derivative_neg :
    ∀ q ∈ Set.Ioo (0 : ℝ) A, ∀ θ ∈ env.Θ,
      deriv (fun x => deriv (fun y => u y θ) x) q < 0
  strict_increasing_differences :
    ∀ qL qH, 0 ≤ qL → qL < qH → qH ≤ A →
      ∀ θL ∈ env.Θ, ∀ θH ∈ env.Θ, θL ≤ θH → θL ≠ θH →
        u qH θH - u qL θH > u qH θL - u qL θL
  demand : ℝ → TypeVector env.d → ℝ
  demand_feasible :
    ∀ p θ, θ ∈ env.Θ → demand p θ ∈ Set.Icc (0 : ℝ) A
  demand_optimal :
    ∀ p θ, θ ∈ env.Θ → ∀ q ∈ Set.Icc (0 : ℝ) A,
      u q θ - p * q ≤ u (demand p θ) θ - p * demand p θ
  demand_unique :
    ∀ p θ, θ ∈ env.Θ → ∀ q ∈ Set.Icc (0 : ℝ) A,
      (∀ r ∈ Set.Icc (0 : ℝ) A, u r θ - p * r ≤ u q θ - p * q) → q = demand p θ

abbrev ReducedAllocation (M : MainModel) := TypeVector M.env.d → ℝ
abbrev FullAllocation (M : MainModel) := TypeVector M.env.d → NNReal → ℝ
abbrev FullPayment (M : MainModel) := TypeVector M.env.d → NNReal → ℝ

def QuantityFeasible (M : MainModel) (q : ℝ) : Prop := q ∈ Set.Icc (0 : ℝ) M.A

/-- The direct-mechanism IC condition (IC), with reports ranging over the full product type
rectangle and all nonnegative externality reports. -/
def IncentiveCompatible (M : MainModel) (q : FullAllocation M) (t : FullPayment M) : Prop :=
  (∀ θ ∈ M.env.Θ, ∀ ξ, QuantityFeasible M (q θ ξ)) ∧
  ∀ θ ∈ M.env.Θ, ∀ ξ, ∀ θhat ∈ M.env.Θ, ∀ ξhat,
    M.u (q θ ξ) θ - t θ ξ ≥ M.u (q θhat ξhat) θ - t θhat ξhat

def Implementable (M : MainModel) (q : FullAllocation M) : Prop :=
  ∃ t : FullPayment M, IncentiveCompatible M q t

/-- A reduced allocation is feasible for `(P*)` exactly when it is `F`-a.e. measurable and is the
`F`-a.e., externality-report-independent representative of an implementable direct mechanism.
Measurability is required only `F`-a.e.: functions such as `max (D(c,θ)) q̲` are built from model
fields constrained only on `Θ`, and allocations agreeing `F`-a.e. are identified (PDF p. 9). -/
def ReducedImplementable (M : MainModel) (q : ReducedAllocation M) : Prop :=
  AEMeasurable q M.env.F ∧
  (∀ θ ∈ M.env.Θ, QuantityFeasible M (q θ)) ∧
  ∃ qfull : FullAllocation M, Implementable M qfull ∧
    ∀ᵐ θ ∂M.env.F, θ ∈ M.env.Θ → ∀ ξ, qfull θ ξ = q θ

inductive SelectionBenchmark
  | unknown
  | positive
  | negative
  deriving DecidableEq

inductive ExternalitySign
  | positive
  | negative
  deriving DecidableEq

abbrev ConditionalMean (E : TypeEnvironment) := TypeVector E.d → NNReal

/-- `M₀`: nonnegative measurable conditional means with finite `F`-mean `μ`. Integrability is
explicit so Lean's zero value for a nonintegrable Bochner integral cannot make the condition vacuous. -/
def InMZero (E : TypeEnvironment) (μ : ℝ) (m : ConditionalMean E) : Prop :=
  Measurable (fun θ => (m θ : ℝ)) ∧
  Integrable (fun θ => (m θ : ℝ)) E.F ∧
  ∫ θ, (m θ : ℝ) ∂E.F = μ

def SelectionCovariance (E : TypeEnvironment) (μ : ℝ) (m : ConditionalMean E)
    (φ : TypeVector E.d → ℝ) : ℝ :=
  ∫ θ, ((m θ : ℝ) - μ) * φ θ ∂E.F

/-- The multidimensional `M₀`, `M₊`, and `M₋` sets. The test functions are exactly the bounded,
measurable, coordinatewise nondecreasing real functions on the product rectangle. -/
def InSelectionSet (E : TypeEnvironment) (μ : ℝ) (b : SelectionBenchmark)
    (m : ConditionalMean E) : Prop :=
  InMZero E μ m ∧
  match b with
  | .unknown => True
  | .positive => ∀ φ, Measurable φ → E.Bounded φ → E.Nondecreasing φ →
      0 ≤ SelectionCovariance E μ m φ
  | .negative => ∀ φ, Measurable φ → E.Bounded φ → E.Nondecreasing φ →
      SelectionCovariance E μ m φ ≤ 0

def Welfare (M : MainModel) (sign : ExternalitySign) (q : ReducedAllocation M)
    (m : ConditionalMean M.env) : ℝ :=
  ∫ θ, M.u (q θ) θ +
    (match sign with | .positive => (m θ : ℝ) - M.c | .negative => -((m θ : ℝ)) - M.c) * q θ
    ∂M.env.F

/-- `v` is the actual infimum in Nature's problem; this relational encoding avoids the default
values of `sInf` on empty or unbounded sets. -/
def IsWorstCaseValue (M : MainModel) (μ : ℝ) (sign : ExternalitySign)
    (b : SelectionBenchmark) (q : ReducedAllocation M) (v : ℝ) : Prop :=
  (∀ m, InSelectionSet M.env μ b m → v ≤ Welfare M sign q m) ∧
  ∀ z, (∀ m, InSelectionSet M.env μ b m → z ≤ Welfare M sign q m) → z ≤ v

/-- Optimality compares against the paper's whole implementable policy class. -/
def RobustlyOptimal (M : MainModel) (μ : ℝ) (sign : ExternalitySign)
    (b : SelectionBenchmark) (q : ReducedAllocation M) : Prop :=
  ReducedImplementable M q ∧
  ∃ v, IsWorstCaseValue M μ sign b q v ∧
    ∀ r, ReducedImplementable M r → ∀ w, IsWorstCaseValue M μ sign b r w → w ≤ v

def UniquelyRobustlyOptimal (M : MainModel) (μ : ℝ) (sign : ExternalitySign)
    (b : SelectionBenchmark) (q : ReducedAllocation M) : Prop :=
  RobustlyOptimal M μ sign b q ∧
  ∀ r, RobustlyOptimal M μ sign b r → M.env.AEEq r q

/-- Implementation by the linear per-unit price `p`; relative to marginal cost `c`, this is a
subsidy `c-p` or tax `p-c`. -/
def LinearPriceImplements (M : MainModel) (p : ℝ) (q : ReducedAllocation M) : Prop :=
  ReducedImplementable M q ∧ ∀ θ ∈ M.env.Θ, q θ = M.demand p θ

/-- The hard lower constraint combined with the linear price `p`. -/
def FloorPriceImplements (M : MainModel) (p floor : ℝ) (q : ReducedAllocation M) : Prop :=
  ReducedImplementable M q ∧ floor ∈ Set.Icc (0 : ℝ) M.A ∧
  ∀ θ ∈ M.env.Θ, q θ = max (M.demand p θ) floor

/-! Unit-demand extension. -/

structure UnitDemandModel where
  env : TypeEnvironment
  c : ℝ
  c_pos : 0 < c
  v : TypeVector env.d → ℝ
  v_nonnegative : ∀ θ ∈ env.Θ, 0 ≤ v θ
  v_continuous : ContinuousOn v env.Θ
  v_nondecreasing : env.Nondecreasing v

abbrev UnitAllocation (M : UnitDemandModel) := TypeVector M.env.d → ℝ
abbrev UnitPayment (M : UnitDemandModel) := TypeVector M.env.d → ℝ

def UnitIC (M : UnitDemandModel) (q : UnitAllocation M) (t : UnitPayment M) : Prop :=
  ∀ θ ∈ M.env.Θ, ∀ θhat ∈ M.env.Θ,
    M.v θ * q θ - t θ ≥ M.v θ * q θhat - t θhat

def UnitImplementable (M : UnitDemandModel) (q : UnitAllocation M) : Prop :=
  AEMeasurable q M.env.F ∧ (∀ θ ∈ M.env.Θ, q θ ∈ Set.Icc (0 : ℝ) 1) ∧
  ∃ t : UnitPayment M, AEMeasurable t M.env.F ∧ UnitIC M q t

def UnitWelfare (M : UnitDemandModel) (q : UnitAllocation M)
    (m : ConditionalMean M.env) : ℝ :=
  ∫ θ, (M.v θ - M.c + (m θ : ℝ)) * q θ ∂M.env.F

def UnitWorstCaseValue (M : UnitDemandModel) (μ : ℝ) (b : SelectionBenchmark)
    (q : UnitAllocation M) (z : ℝ) : Prop :=
  (∀ m, InSelectionSet M.env μ b m → z ≤ UnitWelfare M q m) ∧
  ∀ y, (∀ m, InSelectionSet M.env μ b m → y ≤ UnitWelfare M q m) → y ≤ z

def UnitOptimal (M : UnitDemandModel) (μ : ℝ) (b : SelectionBenchmark)
    (q : UnitAllocation M) : Prop :=
  UnitImplementable M q ∧ ∃ z, UnitWorstCaseValue M μ b q z ∧
    ∀ r, UnitImplementable M r → ∀ y, UnitWorstCaseValue M μ b r y → y ≤ z

def UnitLinearPriceImplements (M : UnitDemandModel) (p : ℝ) (q : UnitAllocation M) : Prop :=
  UnitImplementable M q ∧ ∀ θ ∈ M.env.Θ, q θ = if M.v θ > p then 1 else 0

/-! Revenue-concerns extension `(R*)`. -/

def ReducedIC (M : MainModel) (q t : TypeVector M.env.d → ℝ) : Prop :=
  ∀ θ ∈ M.env.Θ, ∀ θhat ∈ M.env.Θ,
    M.u (q θ) θ - t θ ≥ M.u (q θhat) θ - t θhat

def RevenueFeasible (M : MainModel) (U : ℝ) (q t : TypeVector M.env.d → ℝ) : Prop :=
  AEMeasurable q M.env.F ∧ AEMeasurable t M.env.F ∧
  (∀ θ ∈ M.env.Θ, QuantityFeasible M (q θ)) ∧ ReducedIC M q t ∧
  U ≤ ∫ θ, M.u (q θ) θ - t θ ∂M.env.F

def RevenuePayoff (M : MainModel) (lambda : ℝ) (q t : TypeVector M.env.d → ℝ)
    (m : ConditionalMean M.env) : ℝ :=
  ∫ θ, (m θ : ℝ) * q θ + lambda * (t θ - M.c * q θ) ∂M.env.F

def RevenueWorstCaseValue (M : MainModel) (μ lambda : ℝ) (b : SelectionBenchmark)
    (q t : TypeVector M.env.d → ℝ) (z : ℝ) : Prop :=
  (∀ m, InSelectionSet M.env μ b m → z ≤ RevenuePayoff M lambda q t m) ∧
  ∀ y, (∀ m, InSelectionSet M.env μ b m → y ≤ RevenuePayoff M lambda q t m) → y ≤ z

def RevenueOptimalMechanism (M : MainModel) (μ lambda U : ℝ) (b : SelectionBenchmark)
    (q t : TypeVector M.env.d → ℝ) : Prop :=
  RevenueFeasible M U q t ∧ ∃ z, RevenueWorstCaseValue M μ lambda b q t z ∧
    ∀ r s, RevenueFeasible M U r s → ∀ y, RevenueWorstCaseValue M μ lambda b r s y → y ≤ z

def RevenueOptimalAllocation (M : MainModel) (μ lambda U : ℝ) (b : SelectionBenchmark)
    (q : TypeVector M.env.d → ℝ) : Prop :=
  ∃ t, RevenueOptimalMechanism M μ lambda U b q t

def UniquelyRevenueOptimalAllocation (M : MainModel) (μ lambda U : ℝ)
    (b : SelectionBenchmark) (q : TypeVector M.env.d → ℝ) : Prop :=
  RevenueOptimalAllocation M μ lambda U b q ∧
  ∀ r, RevenueOptimalAllocation M μ lambda U b r → M.env.AEEq r q

/-! Bounded-support ambiguity and the limiting lower-support problem. -/

def InBoundedSelectionSet (E : TypeEnvironment) (μ : ℝ) (b : SelectionBenchmark)
    (ξlower ξupper : ℝ) (m : ConditionalMean E) : Prop :=
  InSelectionSet E μ b m ∧ ∀ᵐ θ ∂E.F, ξlower ≤ (m θ : ℝ) ∧ (m θ : ℝ) ≤ ξupper

def IsBoundedWorstCaseValue (M : MainModel) (μ : ℝ) (b : SelectionBenchmark)
    (ξlower ξupper : ℝ) (q : ReducedAllocation M) (z : ℝ) : Prop :=
  (∀ m, InBoundedSelectionSet M.env μ b ξlower ξupper m → z ≤ Welfare M .positive q m) ∧
  ∀ y, (∀ m, InBoundedSelectionSet M.env μ b ξlower ξupper m →
    y ≤ Welfare M .positive q m) → y ≤ z

def BoundedRobustlyOptimal (M : MainModel) (μ : ℝ) (b : SelectionBenchmark)
    (ξlower ξupper : ℝ) (q : ReducedAllocation M) : Prop :=
  ReducedImplementable M q ∧ ∃ z, IsBoundedWorstCaseValue M μ b ξlower ξupper q z ∧
    ∀ r, ReducedImplementable M r → ∀ y,
      IsBoundedWorstCaseValue M μ b ξlower ξupper r y → y ≤ z

def UniquelyBoundedRobustlyOptimal (M : MainModel) (μ : ℝ) (b : SelectionBenchmark)
    (ξlower ξupper : ℝ) (q : ReducedAllocation M) : Prop :=
  BoundedRobustlyOptimal M μ b ξlower ξupper q ∧
  ∀ r, BoundedRobustlyOptimal M μ b ξlower ξupper r → M.env.AEEq r q

/-- The optimal worst-case welfare `sup_{q implementable} W_ξ̄(q)` (PDF p. 42), as the least upper
bound of the worst-case values of implementable allocations; attainment is not asserted. -/
def BoundedOptimalValue (M : MainModel) (μ : ℝ) (b : SelectionBenchmark)
    (ξlower ξupper z : ℝ) : Prop :=
  IsLUB {y | ∃ q, ReducedImplementable M q ∧
    IsBoundedWorstCaseValue M μ b ξlower ξupper q y} z

def InLowerBoundSelectionSet (E : TypeEnvironment) (μ : ℝ) (b : SelectionBenchmark)
    (ξlower : ℝ) (m : ConditionalMean E) : Prop :=
  InSelectionSet E μ b m ∧ ∀ᵐ θ ∂E.F, ξlower ≤ (m θ : ℝ)

def IsLowerBoundWorstCaseValue (M : MainModel) (μ : ℝ) (b : SelectionBenchmark)
    (ξlower : ℝ) (q : ReducedAllocation M) (z : ℝ) : Prop :=
  (∀ m, InLowerBoundSelectionSet M.env μ b ξlower m → z ≤ Welfare M .positive q m) ∧
  ∀ y, (∀ m, InLowerBoundSelectionSet M.env μ b ξlower m →
    y ≤ Welfare M .positive q m) → y ≤ z

def LowerBoundRobustlyOptimal (M : MainModel) (μ : ℝ) (b : SelectionBenchmark)
    (ξlower : ℝ) (q : ReducedAllocation M) : Prop :=
  ReducedImplementable M q ∧ ∃ z, IsLowerBoundWorstCaseValue M μ b ξlower q z ∧
    ∀ r, ReducedImplementable M r → ∀ y,
      IsLowerBoundWorstCaseValue M μ b ξlower r y → y ≤ z

def UniquelyLowerBoundRobustlyOptimal (M : MainModel) (μ : ℝ) (b : SelectionBenchmark)
    (ξlower : ℝ) (q : ReducedAllocation M) : Prop :=
  LowerBoundRobustlyOptimal M μ b ξlower q ∧
  ∀ r, LowerBoundRobustlyOptimal M μ b ξlower r → M.env.AEEq r q

/-! Regulatory uncertainty, Supplemental Appendix B. -/

structure RegulatoryModel where
  Θ : Set ℝ
  measurable_Θ : MeasurableSet Θ
  F : Measure ℝ
  probability : IsProbabilityMeasure F
  supported_on_Θ : F Θᶜ = 0
  A : ℝ
  A_pos : 0 < A
  μ : ℝ
  μ_nonnegative : 0 ≤ μ
  C : ℝ → ℝ → ℝ
  C_nonnegative : ∀ q ∈ Set.Icc (0 : ℝ) A, ∀ θ ∈ Θ, 0 ≤ C q θ
  /-- `E_F[C(q,θ)]` is meaningful: each quantity's cost is measurable in the state. -/
  C_measurable : ∀ q ∈ Set.Icc (0 : ℝ) A, Measurable (fun θ => C q θ)
  /-- `C_q` exists on `[0,A]` (one-sided at the endpoints). -/
  C_differentiable : ∀ θ ∈ Θ,
    DifferentiableOn ℝ (fun q => C q θ) (Set.Icc (0 : ℝ) A)
  Cq_pos : ∀ q ∈ Set.Ioo (0 : ℝ) A, ∀ θ ∈ Θ,
    0 < deriv (fun x => C x θ) q
  Cqq_pos : ∀ q ∈ Set.Ioo (0 : ℝ) A, ∀ θ ∈ Θ,
    0 < deriv (fun x => deriv (fun y => C y θ) x) q
  Cqθ_pos : ∀ q ∈ Set.Ioo (0 : ℝ) A, ∀ θ ∈ Θ,
    0 < deriv (fun z => deriv (fun x => C x z) q) θ
  cost_integrable : Integrable (fun θ => C A θ) F

abbrev RegSchedule := ℝ → EReal
abbrev RegAllocation := ℝ → ℝ

def RegScheduleAdmissible (T : RegSchedule) : Prop := ∀ q, T q ≠ ⊥

def InducedBySchedule (M : RegulatoryModel) (T : RegSchedule) (q : RegAllocation) : Prop :=
  RegScheduleAdmissible T ∧ Measurable q ∧
  (∀ θ ∈ M.Θ, q θ ∈ Set.Icc (0 : ℝ) M.A) ∧
  ∀ θ ∈ M.Θ, ∀ r ∈ Set.Icc (0 : ℝ) M.A,
    (M.C (q θ) θ : EReal) + T (q θ) ≤ (M.C r θ : EReal) + T r

def RegInMZero (M : RegulatoryModel) (m : ℝ → NNReal) : Prop :=
  Measurable (fun θ => (m θ : ℝ)) ∧ Integrable (fun θ => (m θ : ℝ)) M.F ∧
  ∫ θ, (m θ : ℝ) ∂M.F = M.μ

def RegWelfare (M : RegulatoryModel) (q : RegAllocation) (m : ℝ → NNReal) : ℝ :=
  ∫ θ, (m θ : ℝ) * q θ - M.C (q θ) θ ∂M.F

def RegWorstCaseValue (M : RegulatoryModel) (q : RegAllocation) (z : ℝ) : Prop :=
  (∀ m, RegInMZero M m → z ≤ RegWelfare M q m) ∧
  ∀ y, (∀ m, RegInMZero M m → y ≤ RegWelfare M q m) → y ≤ z

def RegOptimalAllocation (M : RegulatoryModel) (q : RegAllocation) : Prop :=
  (∃ T, InducedBySchedule M T q) ∧ ∃ z, RegWorstCaseValue M q z ∧
    ∀ T r, InducedBySchedule M T r → ∀ y, RegWorstCaseValue M r y → y ≤ z

def UniquelyRegOptimalAllocation (M : RegulatoryModel) (q : RegAllocation) : Prop :=
  RegOptimalAllocation M q ∧ ∀ r, RegOptimalAllocation M r → r =ᵐ[M.F] q

def hardFloorSchedule (floor : ℝ) : RegSchedule :=
  fun q => if floor ≤ q then 0 else ⊤

/-! Costly screening, Supplemental Appendix C. -/

structure ScreeningModel where
  lower : ℝ
  upper : ℝ
  lower_nonnegative : 0 ≤ lower
  lower_lt_upper : lower < upper
  F : Measure ℝ
  probability : IsProbabilityMeasure F
  positive_density : HasPositiveDensityOn F (Set.Icc lower upper)
  Q : ℝ
  Q_pos : 0 < Q
  Q_lt_one : Q < 1
  μ : ℝ
  μ_pos : 0 < μ

abbrev ScreeningAllocation := ℝ → ℝ
abbrev WaitingTime := ℝ → ℝ

def ScreeningFeasible (M : ScreeningModel) (q : ScreeningAllocation) (t : WaitingTime) : Prop :=
  Measurable q ∧ Measurable t ∧
  (∀ θ ∈ Set.Icc M.lower M.upper, q θ ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ t θ) ∧
  (∀ θ ∈ Set.Icc M.lower M.upper, ∀ θhat ∈ Set.Icc M.lower M.upper,
    θ * q θ - t θ ≥ θ * q θhat - t θhat) ∧
  ∫ θ, q θ ∂M.F ≤ M.Q

def ScreeningInMZero (M : ScreeningModel) (m : ℝ → NNReal) : Prop :=
  Measurable (fun θ => (m θ : ℝ)) ∧ Integrable (fun θ => (m θ : ℝ)) M.F ∧
  ∫ θ, (m θ : ℝ) ∂M.F = M.μ

def ScreeningWelfare (M : ScreeningModel) (q : ScreeningAllocation) (t : WaitingTime)
    (m : ℝ → NNReal) : ℝ :=
  ∫ θ, (m θ : ℝ) * (θ * q θ - t θ) ∂M.F

def ScreeningWorstCaseValue (M : ScreeningModel) (q : ScreeningAllocation)
    (t : WaitingTime) (z : ℝ) : Prop :=
  (∀ m, ScreeningInMZero M m → z ≤ ScreeningWelfare M q t m) ∧
  ∀ y, (∀ m, ScreeningInMZero M m → y ≤ ScreeningWelfare M q t m) → y ≤ z

def ScreeningOptimal (M : ScreeningModel) (q : ScreeningAllocation) (t : WaitingTime) : Prop :=
  ScreeningFeasible M q t ∧ ∃ z, ScreeningWorstCaseValue M q t z ∧
    ∀ r s, ScreeningFeasible M r s → ∀ y, ScreeningWorstCaseValue M r s y → y ≤ z

def UniquelyScreeningOptimal (M : ScreeningModel) (q : ScreeningAllocation)
    (t : WaitingTime) : Prop :=
  ScreeningOptimal M q t ∧ ∀ r s, ScreeningOptimal M r s → r =ᵐ[M.F] q ∧ s =ᵐ[M.F] t

end RobustRegulation


