-- Prove2me | Definitions.hex_1d.hex_0a.Def_SingularityLab_C2Context_Geometry_C2HPCurveClassLocal
-- name    : SingularityLab_C2Context_Geometry_C2HPCurveClassLocal
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:19:57.531268+00:00
-- url     : https://prove2.me/theorems/1d0a8b6b-90d4-5c06-b335-76cf20888c2e
-- title:
--   Primary continuous causal curves from smooth timelike approximants
-- statement:
--   A smooth timelike curve piece has C∞ coordinate regularity and everywhere strictly future timelike velocity, including its segment endpoints. The primary continuous causal-curve predicate requires a nonempty closed connected parameter set, continuity on that set, and smooth timelike approximants between arbitrary endpoint neighborhoods inside every open neighborhood of each compact subcurve image.
--
--   The quantifiers permit varying approximant endpoints. This is the actual neighborhood formulation used by the primary-curve causal statements.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HPCurveClassLocal.lean, retained declarations within lines 25–60. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HPCurveClassLocal.lean#L25-L60. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- GENUINE C-infinity regularity at EVERY closed-segment point, including both
endpoints, and EVERYWHERE strictly timelike future velocity. No zero-speed
reparameterization can satisfy the strict actual norm condition. -/
def C2SmoothTLPiece (σ : ℝ → X) (a b : ℝ) : Prop :=
  a < b ∧ ∀ t ∈ Icc a b, ContinuousAt σ t ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun r => chartAt E (σ t) (σ r)) t ∧
    S.gA σ (vel σ) (vel σ) t < 0 ∧ S.IsFutureVecC2 (σ t) (vel σ t)





/-- Primary HP p533 footnote, with endpoint neighborhoods (equivalently open
endpoint neighborhoods) and an open set containing the WHOLE subcurve image.
This stores only actual smooth timelike approximants, no endpoint-causal field. -/
def C2HPTimelikeApproxOn (c : ℝ → X) (I : Set ℝ) : Prop :=
  ∀ u v : ℝ, u < v → Icc u v ⊆ I → ∀ A B G : Set X,
    A ∈ 𝓝 (c u) → B ∈ 𝓝 (c v) → IsOpen G →
    (∀ t ∈ Icc u v, c t ∈ G) →
    ∃ (σ : ℝ → X) (a b : ℝ), S.C2SmoothTLPiece σ a b ∧
      σ a ∈ A ∧ σ b ∈ B ∧ ∀ t ∈ Icc a b, σ t ∈ G

/-- Actual primary-paper neighborhood version on a connected closed parameter
portion. Degenerate singleton portions are allowed; their endpoint relation
will be reflexive. Infinite closed portions are tested on EVERY compact subinterval. -/
def C2HPCausalCurveOn (c : ℝ → X) (I : Set ℝ) : Prop :=
  IsClosed I ∧ IsPreconnected I ∧ I.Nonempty ∧ ContinuousOn c I ∧
    S.C2HPTimelikeApproxOn c I

variable {S}



variable (S)



variable {S}













end LorentzSpacetimeC2
end SingularityLab.Geometry


