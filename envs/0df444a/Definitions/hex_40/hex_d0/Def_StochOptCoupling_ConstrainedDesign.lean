-- Prove2me | Definitions.hex_40.hex_d0.Def_StochOptCoupling_ConstrainedDesign
-- name    : StochOptCoupling_ConstrainedDesign
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:12.846736+00:00
-- url     : https://prove2.me/theorems/40d0433d-669d-5459-a353-6c9d365faa89
-- title:
--   Section 4.1.2: constrained information design: feasibility, constrained value and optimality, the [−Φ(P)]-envelope and value elimination
-- statement:
--   Let $\mathcal P$ be a set of kernels on $X$ and $f:X\to\mathbb R$.
--
--   - At the prior $x$, a posterior distribution $\nu$ is **feasible** if $\delta_x\preceq^{\mathcal P}\nu$.
--   - The **constrained value** is $V^{\mathcal P}_f(\delta_x)=\max\{\int f\,d\nu:\nu\text{ feasible at }x\}$, written as a supremum.
--   - $\nu$ is **constrained-optimal** at $x$ if it is feasible and maximizes $\int f\,d\nu$ among feasible $\nu$.
--   - The **$[-\Phi(\mathcal P)]$-envelope** is $\hat f(y)=\inf\{g(y):-g\in\Phi(\mathcal P),\ g\ge f\}$.
--   - For $X=\Delta(\Omega)$, the constrained problem is **value-eliminating** if at some prior $x$ the constrained designer cannot benefit ($V^{\mathcal P}_f(\delta_x)=f(x)$) while the unconstrained designer strictly benefits. The unconstrained designer may use every martingale kernel.
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Section 4.1.2, p. 28 (PDF 28)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs
import Definitions.hex_17.hex_21.Def_StochOptCoupling_BayesPlausible

open MeasureTheory ProbabilityTheory

namespace StochOptCoupling

section General

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A posterior distribution `ν` is feasible at the prior `x` under the technology `Ps`
(Section 4.1.2, p. 28): `δ_x ⪯^Ps ν`. -/
def IsFeasibleSignal (Ps : Set (Kernel X X)) (x : X) (ν : ProbabilityMeasure X) : Prop :=
  InfoLE Ps (diracPM x) ν

/-- The constrained value (p. 28): `V^Ps_f(δ_x) = max_{δ_x ⪯^Ps ν} ∫ f dν`, written as a supremum. -/
noncomputable def constrValue (Ps : Set (Kernel X X)) (f : X → ℝ) (x : X) : ℝ :=
  sSup ((fun ν : ProbabilityMeasure X => ∫ y, f y ∂(ν : Measure X)) '' {ν | IsFeasibleSignal Ps x ν})

/-- `ν` is constrained-optimal at the prior `x` (p. 29): feasible, and it maximizes `∫ f dν` among
feasible posterior distributions. -/
def IsConstrainedOptimal (Ps : Set (Kernel X X)) (f : X → ℝ) (x : X) (ν : ProbabilityMeasure X) :
    Prop :=
  IsFeasibleSignal Ps x ν ∧
    ∀ ν', IsFeasibleSignal Ps x ν' → ∫ y, f y ∂(ν' : Measure X) ≤ ∫ y, f y ∂(ν : Measure X)

/-- The `[-Φ(Ps)]`-envelope `f̂` of `f` (p. 29): `f̂(y) = inf {g(y) : -g ∈ Φ(Ps), g ≥ f}`. -/
noncomputable def hatEnvelope (Ps : Set (Kernel X X)) (f : X → ℝ) : X → ℝ :=
  envelope {g | (fun y => -g y) ∈ Phi Ps} f

end General

section Beliefs

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

/-- The constrained problem with technology `Ps` is value-eliminating (p. 29): at some prior `x` the
constrained designer cannot benefit (`V^Ps_f(δ_x) = f(x)`) while the unconstrained designer (all
martingale kernels) strictly benefits. -/
def IsValueEliminating (Ps : Set (Kernel (ProbabilityMeasure Ω) (ProbabilityMeasure Ω)))
    (f : ProbabilityMeasure Ω → ℝ) : Prop :=
  ∃ x, constrValue Ps f x = f x ∧ f x < constrValue martingaleKernels f x

end Beliefs

end StochOptCoupling


