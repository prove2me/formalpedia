-- Prove2me | Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
-- name    : SingularityLab_C2ProofContext_Geometry_SG23Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:30:22.395193+00:00
-- url     : https://prove2.me/theorems/646c39c3-5eaf-5d20-8019-84fc0a49a490
-- title:
--   Singularity Theorems II: SG23Spec construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.SG23Spec`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.SG23Spec.EnergyProps`, `SingularityLab.Geometry.SG23Spec.RadialFamilyProps`, `SingularityLab.Geometry.SG23Spec.RadialJacobiProps`, `SingularityLab.Geometry.SG23Spec.RadialSecondVariation`, `SingularityLab.Geometry.SG23Spec.gPU`, `SingularityLab.Geometry.SG23Spec.gSecond`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG23Spec.lean, retained whole commands within lines 48–149. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG23Spec.lean#L48-L149. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG23Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- §3 items 1–3: the actual radial family on the common box `(−η,η) × (L,R)`. -/
def RadialFamilyProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (η L R : ℝ) :
    Prop :=
  (∀ t ∈ Ioo L R, Ioo (-η) η ⊆ S.radialDom γ V t ∧
    S.IsSpacetimeGeodesic (S.radialCurve γ V t) (S.radialDom γ V t) ∧
    S.IsSpacetimeGeodesic (S.radialCurve γ V t) (Ioo (-η) η) ∧
    S.radialVar γ V 0 t = γ t ∧ vel (E := E) (S.radialCurve γ V t) 0 = V t) ∧
  ContinuousOn (fun p : ℝ × ℝ => S.radialVar γ V p.1 p.2) (Ioo (-η) η ×ˢ Ioo L R) ∧
  (∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X → ∀ p ∈ Ioo (-η) η ×ˢ Ioo L R,
    S.radialVar γ V p.1 p.2 ∈ e.source →
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => phaseRead e (S.radialCurve γ V) q.2 q.1) p) ∧
  (∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo L R, ContinuousAt (S.radialSlice γ V s) t ∧
    ContDiffAt ℝ 1 (fun r => chartAt E (S.radialVar γ V s t) (S.radialVar γ V s r)) t) ∧
  (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ t₁ ∈ Ioo L R, γ t₁ ∈ e.source →
    ContDiffAt ℝ 1 (radialZeta e γ V) t₁ ∧
    ∃ (ε ρ : ℝ) (W : Set (E × E)) (Φ : ℝ × (E × E) → E × E),
      (S.metric e he).IsC1PhaseFlow 0 ε W Φ ∧ 0 < ρ ∧
      ∀ t ∈ Ioo (t₁ - ρ) (t₁ + ρ), γ t ∈ e.source ∧ radialZeta e γ V t ∈ W ∧
        ∀ s ∈ Ioo (-ε) ε, S.radialVar γ V s t = phaseCurve e Φ (radialZeta e γ V t) s) ∧
  (∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo L R, ∃ e : OpenPartialHomeomorph X E, e ∈ atlas E X ∧
    γ t ∈ e.source ∧ S.LocRep e 0 s (radialZeta e γ V t) ∧
    ∀ t' : ℝ, γ t' ∈ e.source → S.famC e 0 (radialZeta e γ V t') = S.radialCurve γ V t')

/-- §3 items 4–5: `U = ∂ₜF` is an actual Jacobi field along every `α_t`, with the actual flow
readings and joint continuity. -/
def RadialJacobiProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (η L R : ℝ) :
    Prop :=
  (∀ t ∈ Ioo L R, S.IsJacobiAlong (S.radialCurve γ V t) (S.radialU γ V t) (Ioo (-η) η)) ∧
  (∀ t ∈ Ioo L R, S.radialU γ V t 0 = vel γ t ∧ S.radialP γ V t 0 = S.covDA γ V t) ∧
  (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo L R,
    S.radialVar γ V s t ∈ e.source →
    HasDerivAt (fun t' => phaseRead e (S.radialCurve γ V) t' s)
      (rep e (S.radialCurve γ V t) (S.radialU γ V t) s,
        rep e (S.radialCurve γ V t) (S.radialP γ V t) s -
          (S.metric e he).Γ (phaseRead e (S.radialCurve γ V) t s).1
            (phaseRead e (S.radialCurve γ V) t s).2
            (rep e (S.radialCurve γ V t) (S.radialU γ V t) s)) t) ∧
  (∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X → ∀ p ∈ Ioo (-η) η ×ˢ Ioo L R,
    S.radialVar γ V p.1 p.2 ∈ e.source →
    ContinuousAt (fun q : ℝ × ℝ => rep e (S.radialCurve γ V q.2) (S.radialU γ V q.2) q.1) p ∧
    ContinuousAt (fun q : ℝ × ℝ => rep e (S.radialCurve γ V q.2) (S.radialP γ V q.2) q.1) p ∧
    ContinuousAt (fun q : ℝ × ℝ => rep e (S.radialCurve γ V q.2) (S.radialW γ V q.2) q.1) p)

/-- `e_s / 2 = g(P, U)` along `α_t` at `s`. -/
noncomputable def gPU (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (s t : ℝ) : ℝ :=
  S.gA (S.radialCurve γ V t) (S.radialP γ V t) (S.radialU γ V t) s

/-- `e_ss / 2 = g(P, P) − g(R(U,W)W, U)` along `α_t` at `s`. -/
noncomputable def gSecond (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (s t : ℝ) : ℝ :=
  S.gA (S.radialCurve γ V t) (S.radialP γ V t) (S.radialP γ V t) s -
    S.gA (S.radialCurve γ V t)
      (S.riemA (S.radialCurve γ V t) (S.radialU γ V t) (S.radialW γ V t) (S.radialW γ V t))
      (S.radialU γ V t) s

/-- §4: the actual `s`-direction energy bridge (only `s` derivatives, legal integral
derivatives). -/
def EnergyProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (a b η L R : ℝ) :
    Prop :=
  (∀ t ∈ Ioo L R, ∀ s ∈ Ioo (-η) η,
    HasDerivAt (fun σ => S.energyDensity γ V σ t) (2 * gPU S γ V s t) s ∧
    HasDerivAt (fun σ => 2 * gPU S γ V σ t) (2 * gSecond S γ V s t) s) ∧
  (∀ t ∈ Ioo L R, S.energyDensity γ V 0 t = S.gA γ (vel γ) (vel γ) t ∧
    2 * gPU S γ V 0 t = 2 * S.gA γ (S.covDA γ V) (vel γ) t ∧
    2 * gSecond S γ V 0 t = 2 * S.indexDensity γ V t) ∧
  ContinuousOn (fun p : ℝ × ℝ => S.energyDensity γ V p.1 p.2) (Ioo (-η) η ×ˢ Ioo L R) ∧
  ContinuousOn (fun p : ℝ × ℝ => 2 * gPU S γ V p.1 p.2) (Ioo (-η) η ×ˢ Ioo L R) ∧
  ContinuousOn (fun p : ℝ × ℝ => 2 * gSecond S γ V p.1 p.2) (Ioo (-η) η ×ˢ Ioo L R) ∧
  IntervalIntegrable (S.indexDensity γ V) volume a b ∧
  (∀ s ∈ Ioo (-η) η, IntervalIntegrable (fun t => S.energyDensity γ V s t) volume a b) ∧
  ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
    (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun σ => S.curveEnergyC2 (S.radialSlice γ V σ) a b)
      (∫ t in a..b, gPU S γ V s t) s) ∧
    (∫ t in a..b, gPU S γ V 0 t) = S.gA γ V (vel γ) b - S.gA γ V (vel γ) a ∧
    HasDerivAt (fun σ => ∫ t in a..b, gPU S γ V σ t) (S.indexForm γ V a b) 0 ∧
    (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun σ => ∫ t in a..b, S.energyDensity γ V σ t)
      (2 * ∫ t in a..b, gPU S γ V s t) s) ∧
    HasDerivAt (fun σ => 2 * ∫ t in a..b, gPU S γ V σ t) (2 * S.indexForm γ V a b) 0



/-- **§3–§4 target**: the actual radial family, actual `U`-Jacobi field, strict finite-`s`
endpoints for `V a = V b = 0`, and the actual second energy variation `E'' = I`, for any actual
`C²` space-time, any geodesic, any `a < b` with `[a,b] ⊆ I` and any `C¹` field along `γ`. -/
def RadialSecondVariation : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (V : ℝ → E) (a b : ℝ),
    S.IsSpacetimeGeodesic γ I → a < b → Icc a b ⊆ I → C1Along γ V I →
    ∃ η L R : ℝ, 0 < η ∧ L < a ∧ b < R ∧ Ioo L R ⊆ I ∧
      RadialFamilyProps S γ V η L R ∧ RadialJacobiProps S γ V η L R ∧
      EnergyProps S γ V a b η L R ∧
      (V a = 0 → V b = 0 →
        (∀ s : ℝ, S.radialVar γ V s a = γ a ∧ S.radialVar γ V s b = γ b) ∧
        (∫ t in a..b, gPU S γ V 0 t) = 0)



end SG23Spec

end SingularityLab.Geometry


