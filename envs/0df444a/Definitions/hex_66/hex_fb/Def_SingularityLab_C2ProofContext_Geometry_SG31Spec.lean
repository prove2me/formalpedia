-- Prove2me | Definitions.hex_66.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_SG31Spec
-- name    : SingularityLab_C2ProofContext_Geometry_SG31Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:38:55.070112+00:00
-- url     : https://prove2.me/theorems/66fb097a-9954-5390-8d14-a3a31f9d69dd
-- title:
--   Singularity Theorems II: SG31Spec construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.SG31Spec`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.SG31Spec.C2ActualFocusingConsumer`, `SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing`, `SingularityLab.Geometry.SG31Spec.C2ActualTimelikeFocusing`, `SingularityLab.Geometry.SG31Spec.DetZeroConjNull`, `SingularityLab.Geometry.SG31Spec.IsNullFocalForData`, `SingularityLab.Geometry.SG31Spec.SurfaceDataFocalNull`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG31Spec.lean, retained whole commands within lines 96–233. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG31Spec.lean#L96-L233. The GitHub mirror push is a separate publication operation.

import Mathlib
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_a6.hex_03.Def_SingularityLab_C2ProofContext_Geometry_SG30Spec
import Definitions.hex_fe.hex_ff.Def_SingularityLab_C2Context_Geometry_SG31Spec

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
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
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
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
namespace SingularityLab.Geometry.SG29RSpec
end SingularityLab.Geometry.SG29RSpec
namespace SingularityLab.Geometry.SG29Spec
end SingularityLab.Geometry.SG29Spec
namespace SingularityLab.Geometry.SG30Spec
end SingularityLab.Geometry.SG30Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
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
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneC
end SingularityLab.Geometry.LorentzSpacetimeC2.coneC
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneT
end SingularityLab.Geometry.LorentzSpacetimeC2.coneT
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG31Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral MatrixODE Matrix


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]











/-- (Construction) **null focal point of surface-type data** `(e(t₀), B₀)` at `t₁`. -/
def IsNullFocalForData (S : LorentzSpacetimeC2 E X) {d : ℕ} (γ : ℝ → X) (I : Set ℝ)
    (e : Fin d → ℝ → E) (B₀ : Matrix (Fin d) (Fin d) ℝ) (t₀ t₁ : ℝ) : Prop :=
  t₀ ∈ I ∧ t₁ ∈ I ∧ t₀ < t₁ ∧ ∃ (c : Fin d → ℝ) (J : ℝ → E), c ≠ 0 ∧ S.IsJacobiAlong γ J I ∧
    J t₀ = ∑ j, c j • e j t₀ ∧ S.covDA γ J t₀ = ∑ i, (B₀ *ᵥ c) i • e i t₀ ∧
    (∀ t ∈ I, S.gA γ (vel γ) J t = 0) ∧ ∃ β : ℝ, J t₁ = β • vel γ t₁









/-- **Degenerate point-source screen tensor ⇒ actual conjugacy with a screen-nontrivial field**. -/
def DetZeroConjNull (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 →
  ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E) (e J : Fin d → ℝ → E) (a b : ℝ),
    S.IsNullFrameAlong γ l e I → (∀ j, S.IsJacobiAlong γ (J j) I) → a ∈ I → b ∈ I → a < b →
    (∀ j, J j a = 0) → (∀ j, S.covDA γ (J j) a = e j a) →
    (S.jacobiMatA γ e J b).det = 0 →
    S.IsConjugateAlong γ I a b ∧
    ∃ J' : ℝ → E, S.IsJacobiAlong γ J' I ∧ J' a = 0 ∧ J' b = 0 ∧
      (∃ i, S.gA γ (e i) (S.covDA γ J') a ≠ 0) ∧ ∀ μ : ℝ, S.covDA γ J' a ≠ μ • vel γ a





/-- **M1: actual `C²` timelike focusing** on a complete actual timelike geodesic. -/
def C2ActualTimelikeFocusing (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 →
  ∀ γ : ℝ → X, S.IsSpacetimeGeodesic γ univ → (∀ t, S.gA γ (vel γ) (vel γ) t < 0) →
    PlateauAverageNonneg (S.ricA γ) → (∃ t, IsGenericAtC2 S (γ t) (vel γ t)) →
    S.IsMaximalSpacetimeGeodesic γ univ ∧ ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b

/-- **M2: actual `C²` null (screen) focusing** on a complete actual non-zero null geodesic. -/
def C2ActualNullFocusing (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 →
  ∀ γ : ℝ → X, S.IsSpacetimeGeodesic γ univ → (∀ t, S.gA γ (vel γ) (vel γ) t = 0) →
    (∃ t₀, vel (E := E) γ t₀ ≠ 0) →
    PlateauAverageNonneg (S.ricA γ) → (∃ t, IsGenericAtC2 S (γ t) (vel γ t)) →
    S.IsMaximalSpacetimeGeodesic γ univ ∧ ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b ∧
      ∃ J : ℝ → E, S.IsJacobiAlong γ J univ ∧ J a = 0 ∧ J b = 0 ∧
        ∀ μ : ℝ, S.covDA γ J a ≠ μ • vel γ a





/-- **Null focal point of surface-type data with negative expansion** (trapped-surface type). -/
def SurfaceDataFocalNull (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → 0 < d →
  ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E) (e : Fin d → ℝ → E) (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (t₀ t₂ κ : ℝ) (α : ℝ → ℝ),
    S.IsNullFrameAlong γ l e I → t₀ ∈ I → Icc t₀ t₂ ⊆ I → B₀ᵀ = B₀ → B₀.trace = -(d * κ) →
    ContinuousOn α (Icc t₀ t₂) → (∀ t ∈ Icc t₀ t₂, 0 ≤ α t) →
    (∀ t ∈ Icc t₀ t₂, -(d * α t) ≤ S.ricA γ t) → ∫ t in t₀..t₂, α t < κ →
    1 ≤ (κ - ∫ t in t₀..t₂, α t) * (t₂ - t₀) →
    ∃ t₁ ∈ Ioc t₀ t₂, IsNullFocalForData S γ I e B₀ t₀ t₁



/-- **M3: actual HP (3.23)(ii) initial-data consumer on the maximal affine domain.** -/
def C2ActualFocusingConsumer (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → 0 < d →
  ∀ (G : ℝ → X) (D : Set ℝ) (t₁ θ₁ : ℝ),
    S.IsMaximalSpacetimeGeodesic G D → 0 ∈ D → S.gA G (vel G) (vel G) 0 = 0 →
    C2ReconvergingAt S d G D t₁ θ₁ → (∀ t ∈ D, t₁ ≤ t → 0 ≤ S.ricA G t) →
    (∃ b ∈ D, t₁ < b ∧ b ≤ t₁ + d / (-θ₁) ∧ Icc 0 b ⊆ D ∧ S.IsConjugateAlong G D 0 b ∧
        ∀ c ∈ D, b < c → S.CCPiece G 0 c → ∀ C : Set X, IsOpen C →
          (∀ t ∈ Icc 0 c, G t ∈ C) → ¬ SG29Spec.LengthMaxIn S C G 0 c) ∨
      ∀ t ∈ D, t < t₁ + d / (-θ₁)





end SG31Spec

end SingularityLab.Geometry


