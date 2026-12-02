-- Prove2me | Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
-- name    : MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T16:17:55.784462+00:00
-- url     : https://prove2.me/theorems/59f9540a-b716-592e-9384-34644694fd94
-- title:
--   Definitions
-- statement:
--   Definitions and structural lemmas for Definitions, from Philipp Svinger (philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Boundary regularity for nonlocal operators with vanishing horizon development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Interface/Definitions.lean

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Tactic.Linarith
set_option autoImplicit true
open Filter Metric MeasureTheory Set Topology
open scoped ENNReal NNReal Topology ContDiff
namespace MathLeanVanishingHorizonBoundaryReg
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)
structure OperatorParameters (d : ℕ) where
  dimension_pos : 0 < d
  s : ℝ
  sigma : ℝ
  half_lt_s : (1 : ℝ) / 2 < s
  s_lt_one : s < 1
  sigma_pos : 0 < sigma
  sigma_le_one : sigma ≤ 1
def HasTwoSidedBallCondition {d : ℕ} (Ω : Set (Ambient d)) (r : ℝ) : Prop :=
  0 < r ∧
    ∀ z ∈ frontier Ω,
      (∃ xIn, dist xIn z = r ∧ ball xIn r ⊆ Ω) ∧
      (∃ xOut, dist xOut z = r ∧ ball xOut r ⊆ Ωᶜ)
structure BoundaryProblem {d : ℕ} (params : OperatorParameters d) where
  domain : Set (Ambient d)
  isOpen_domain : IsOpen domain
  isConnected_domain : IsConnected domain
  isBounded_domain : Bornology.IsBounded domain
  ballRadius : ℝ
  twoSidedBallCondition : HasTwoSidedBallCondition domain ballRadius
abbrev DomainClosure {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) := {x : Ambient d // x ∈ closure problem.domain}
noncomputable def boundaryDistance {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) (x : Ambient d) : ℝ :=
  infDist x problem.domainᶜ
noncomputable def horizonWeight {d : ℕ} (params : OperatorParameters d)
    (problem : BoundaryProblem params) (x y : Ambient d) : ℝ :=
  ((if dist x y < params.sigma * boundaryDistance problem x then 1 else 0) +
      (if dist x y < params.sigma * boundaryDistance problem y then 1 else 0)) / 2
noncomputable def kernel {d : ℕ} (params : OperatorParameters d)
    (problem : BoundaryProblem params) (x y : Ambient d) : ℝ :=
  Real.rpow (dist x y) (-(d : ℝ) - 2 * params.s) * horizonWeight params problem x y
noncomputable def energy {d : ℕ} (params : OperatorParameters d)
    (problem : BoundaryProblem params) (u v : Ambient d → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ x in problem.domain,
      ∫ y in problem.domain, (u x - u y) * (v x - v y) * kernel params problem x y
noncomputable def fractionalSobolevIntegrand {d : ℕ} (s : ℝ) (u : Ambient d → ℝ)
    (z : Ambient d × Ambient d) : ℝ :=
  (u z.1 - u z.2) ^ 2 * Real.rpow (dist z.1 z.2) (-(d : ℝ) - 2 * s)
noncomputable def fractionalSobolevSeminormSq {d : ℕ} (s : ℝ) (Ω : Set (Ambient d))
    (u : Ambient d → ℝ) : ℝ :=
  ∫ z in Ω ×ˢ Ω, fractionalSobolevIntegrand s u z
noncomputable def fractionalSobolevNorm {d : ℕ} (s : ℝ) (Ω : Set (Ambient d))
    (u : Ambient d → ℝ) : ℝ :=
  Real.sqrt
    ((∫ x in Ω, ‖u x‖ ^ 2) + fractionalSobolevSeminormSq s Ω u)
def InFractionalSobolev {d : ℕ} (s : ℝ) (Ω : Set (Ambient d))
    (u : Ambient d → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict Ω) ∧
    IntegrableOn (fun x ↦ ‖u x‖ ^ 2) Ω ∧
    IntegrableOn (fractionalSobolevIntegrand s u) (Ω ×ˢ Ω)
def IsTestFunction {d : ℕ} (Ω : Set (Ambient d)) (φ : Ambient d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω
def InFractionalSobolevZero {d : ℕ} (s : ℝ) (Ω : Set (Ambient d))
    (u : Ambient d → ℝ) : Prop :=
  InFractionalSobolev s Ω u ∧
    ∃ φ : ℕ → Ambient d → ℝ,
      (∀ n, IsTestFunction Ω (φ n)) ∧
      Tendsto (fun n ↦ fractionalSobolevNorm s Ω (u - φ n)) atTop (𝓝 0)
noncomputable def linftyNormOn {d : ℕ} (Ω : Set (Ambient d))
    (f : Ambient d → ℝ) : ℝ≥0∞ :=
  eLpNorm f ⊤ (volume.restrict Ω)
def IsEssentiallyBoundedOn {d : ℕ} (Ω : Set (Ambient d))
    (f : Ambient d → ℝ) : Prop :=
  MemLp f ⊤ (volume.restrict Ω)
def IsWeakSolution {d : ℕ} (params : OperatorParameters d)
    (problem : BoundaryProblem params) (u f : Ambient d → ℝ) : Prop :=
  ∀ φ : Ambient d → ℝ,
    InFractionalSobolevZero params.s problem.domain φ →
      energy params problem u φ = ∫ x in problem.domain, f x * φ x
noncomputable def boundaryExponent {d : ℕ} (params : OperatorParameters d) : ℝ≥0 := by
  refine ⟨2 * params.s - 1, ?_⟩
  exact (by linarith [params.half_lt_s] : 0 ≤ 2 * params.s - 1)
noncomputable def eSupNorm {X : Type*} (v : X → ℝ) : ℝ≥0∞ :=
  ⨆ x, ENNReal.ofReal ‖v x‖
noncomputable def holderNorm {X : Type*} [PseudoMetricSpace X] (α : ℝ≥0)
    (v : X → ℝ) : ℝ≥0∞ :=
  eSupNorm v + eHolderNorm α v
def IsHolderRepresentative {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) (α : ℝ≥0) (u : Ambient d → ℝ)
    (v : DomainClosure problem → ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict problem.domain,
      ∀ hx : x ∈ closure problem.domain, v ⟨x, hx⟩ = u x) ∧
    MemHolder α v
def IsBoundaryQuotientExtension {d : ℕ} (params : OperatorParameters d)
    (problem : BoundaryProblem params) (α : ℝ≥0) (u : Ambient d → ℝ)
    (q : DomainClosure problem → ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict problem.domain,
      ∀ hx : x ∈ closure problem.domain,
        q ⟨x, hx⟩ =
          u x / Real.rpow (boundaryDistance problem x) (boundaryExponent params : ℝ)) ∧
    MemHolder α q
end MathLeanVanishingHorizonBoundaryReg


