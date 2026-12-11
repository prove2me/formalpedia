-- Prove2me | Definitions.hex_f4.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_SG24Spec
-- name    : SingularityLab_C2ProofContext_Geometry_SG24Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:30:54.702551+00:00
-- url     : https://prove2.me/theorems/f4c68abb-e2a8-5b8f-b829-7c6bfb3e5ab8
-- title:
--   Singularity Theorems II: SG24Spec construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.SG24Spec`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.SG24Spec.BrokenJacobiIndex`, `SingularityLab.Geometry.SG24Spec.ConjugateLonger`, `SingularityLab.Geometry.SG24Spec.PiecewiseLongerProps`, `SingularityLab.Geometry.SG24Spec.ProperTimeFreeProps`, `SingularityLab.Geometry.SG24Spec.SpliceProps`, `SingularityLab.Geometry.SG24Spec.TimelikeFreeVariation`, `SingularityLab.Geometry.SG24Spec.TimelikeSplice`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG24Spec.lean, retained whole commands within lines 83–216. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG24Spec.lean#L83-L216. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec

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
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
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

namespace SG24Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

section Bridge

variable [Fact (Module.finrank ℝ E = 4)]



end Bridge







/-- **§4.4 broken-Jacobi index**: for a conjugate witness `J` on `(t₀, t₁)`, `t₁ < b`, a timelike
end velocity and the actual parallel field `P` with `P(t₁) = −D_tJ(t₁)`, the explicit corrector
`W = φ P`, `α = g(D_tJ(t₁), D_tJ(t₁))`, `β = I_[t₀,t₁](W) + I_[t₁,b](W)`, `ε = α/(|β|+1)` give
orthogonal `C1Along` pieces `V₁ = J + εW` on `[t₀,t₁]`, `V₂ = εW` on `[t₁,b]` with zero outer
values, equal junction values, `I(J) = 0`, `B(J,W) = −α` and total index `−2εα + ε²β < 0`. -/
def BrokenJacobiIndex : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (t₀ t₁ b : ℝ) (J P : ℝ → E),
    S.IsSpacetimeGeodesic γ I → t₀ ∈ I → b ∈ I → t₀ < t₁ → t₁ < b →
    S.IsJacobiAlong γ J I → J t₀ = 0 → S.covDA γ J t₀ ≠ 0 → J t₁ = 0 →
    S.gA γ (vel γ) (vel γ) t₁ < 0 →
    S.IsParallelAlong γ P I → P t₁ = -S.covDA γ J t₁ →
    0 < S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ ∧
    0 < conjEps (S.gA γ (S.covDA γ J) (S.covDA γ J) t₁)
      (S.indexForm γ (conjCorrector P t₀ t₁ b) t₀ t₁ +
        S.indexForm γ (conjCorrector P t₀ t₁ b) t₁ b) ∧
    C1Along γ J I ∧ C1Along γ P I ∧ C1Along γ (conjCorrector P t₀ t₁ b) I ∧
    (∀ t ∈ I, S.gA γ J (vel γ) t = 0 ∧ S.gA γ (conjCorrector P t₀ t₁ b) (vel γ) t = 0) ∧
    conjCorrector P t₀ t₁ b t₀ = 0 ∧ conjCorrector P t₀ t₁ b b = 0 ∧
    conjCorrector P t₀ t₁ b t₁ = P t₁ ∧
    S.indexForm γ J t₀ t₁ = 0 ∧
    S.indexBilin γ J (conjCorrector P t₀ t₁ b) t₀ t₁ =
      -S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ ∧
    ∀ ε : ℝ,
      S.indexForm γ (fun t => J t + ε • conjCorrector P t₀ t₁ b t) t₀ t₁ +
        S.indexForm γ (fun t => ε • conjCorrector P t₀ t₁ b t) t₁ b =
      -2 * ε * S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ +
        ε ^ 2 * (S.indexForm γ (conjCorrector P t₀ t₁ b) t₀ t₁ +
          S.indexForm γ (conjCorrector P t₀ t₁ b) t₁ b) ∧
      (ε = conjEps (S.gA γ (S.covDA γ J) (S.covDA γ J) t₁)
          (S.indexForm γ (conjCorrector P t₀ t₁ b) t₀ t₁ +
            S.indexForm γ (conjCorrector P t₀ t₁ b) t₁ b) →
        -2 * ε * S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ +
          ε ^ 2 * (S.indexForm γ (conjCorrector P t₀ t₁ b) t₀ t₁ +
            S.indexForm γ (conjCorrector P t₀ t₁ b) t₁ b) < 0)

/-- §5 one piece, endpoints **not** fixed: common `δ`, `C¹` future-timelike slices,
`L(0) = b − a`, `L₁(0) = 0`, `L₁'(0) = −I(V)`. -/
def ProperTimeFreeProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (a b η : ℝ) :
    Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
    (∀ s ∈ Icc (-δ) δ, S.IsFutureTimelikeC1On (S.radialSlice γ V s) a b) ∧
    S.properTimeC2 (S.radialSlice γ V 0) a b = b - a ∧
    ∃ L₁ : ℝ → ℝ,
      (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun σ => S.properTimeC2 (S.radialSlice γ V σ) a b)
        (L₁ s) s) ∧
      L₁ 0 = 0 ∧ HasDerivAt L₁ (-S.indexForm γ V a b) 0

/-- **§5 single-piece target without zero endpoints**: unit future-timelike `γ` on `[a,b]`,
`V ⊥ γ'` on `[a,b]`, arbitrary end values. -/
def TimelikeFreeVariation : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (V : ℝ → E) (a b : ℝ),
    S.IsSpacetimeGeodesic γ I → a < b → Icc a b ⊆ I → C1Along γ V I →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1) →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    (∀ t ∈ Icc a b, S.gA γ V (vel γ) t = 0) →
    ∃ η L R : ℝ, 0 < η ∧ L < a ∧ b < R ∧ Ioo L R ⊆ I ∧
      SG23Spec.RadialFamilyProps S γ V η L R ∧ SG23Spec.RadialJacobiProps S γ V η L R ∧
      SG23Spec.EnergyProps S γ V a b η L R ∧ ProperTimeFreeProps S γ V a b η

/-- §5 two adjacent radial pieces `[a,m]`, `[m,b]`: common `δ`, `C¹` future-timelike pieces,
total `Λ(0) = b − a`, `Λ₁(0) = 0`, `Λ₁'(0) = −(I₁ + I₂)`. -/
def SpliceProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V₁ V₂ : ℝ → E) (a m b δ : ℝ) :
    Prop :=
  0 < δ ∧
  (∀ s ∈ Icc (-δ) δ, S.IsFutureTimelikeC1On (S.radialSlice γ V₁ s) a m ∧
    S.IsFutureTimelikeC1On (S.radialSlice γ V₂ s) m b) ∧
  S.properTimeC2 (S.radialSlice γ V₁ 0) a m + S.properTimeC2 (S.radialSlice γ V₂ 0) m b = b - a ∧
  ∃ Λ₁ : ℝ → ℝ,
    (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun σ => S.properTimeC2 (S.radialSlice γ V₁ σ) a m +
      S.properTimeC2 (S.radialSlice γ V₂ σ) m b) (Λ₁ s) s) ∧
    Λ₁ 0 = 0 ∧ HasDerivAt Λ₁ (-(S.indexForm γ V₁ a m + S.indexForm γ V₂ m b)) 0

/-- **§5 two-piece splice target**: orthogonal `C1Along` pieces, zero outer values, equal junction
values (no junction derivative matching): strictly fixed outer endpoints and strictly equal
junction for every finite `s`, the common second-order data, and a negative total index gives an
actually longer piecewise comparison. -/
def TimelikeSplice : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (V₁ V₂ : ℝ → E) (a m b : ℝ),
    S.IsSpacetimeGeodesic γ I → a < m → m < b → Icc a b ⊆ I →
    C1Along γ V₁ I → C1Along γ V₂ I →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1) →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    (∀ t ∈ Icc a m, S.gA γ V₁ (vel γ) t = 0) → (∀ t ∈ Icc m b, S.gA γ V₂ (vel γ) t = 0) →
    V₁ a = 0 → V₁ m = V₂ m → V₂ b = 0 →
    (∀ s : ℝ, S.radialVar γ V₁ s a = γ a ∧ S.radialVar γ V₁ s m = S.radialVar γ V₂ s m ∧
      S.radialVar γ V₂ s b = γ b) ∧
    ∃ δ : ℝ, SpliceProps S γ V₁ V₂ a m b δ ∧
      (S.indexForm γ V₁ a m + S.indexForm γ V₂ m b < 0 → ∃ ε > (0 : ℝ), ∀ s : ℝ, s ≠ 0 →
        |s| < ε →
        S.IsFutureTimelikeC1On (S.radialSlice γ V₁ s) a m ∧
        S.IsFutureTimelikeC1On (S.radialSlice γ V₂ s) m b ∧
        b - a < S.properTimeC2 (S.radialSlice γ V₁ s) a m +
          S.properTimeC2 (S.radialSlice γ V₂ s) m b)

/-- The three-piece output block of the main root (transparent conjunction about actual radial
slices; used verbatim by the plane-wave control). -/
def PiecewiseLongerProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ)
    (a t₀ t₁ b : ℝ) : Prop :=
  ∃ V₀ V₁ V₂ : ℝ → E,
    C1Along γ V₀ I ∧ C1Along γ V₁ I ∧ C1Along γ V₂ I ∧
    (∀ t ∈ Icc a t₀, S.gA γ V₀ (vel γ) t = 0) ∧ (∀ t ∈ Icc t₀ t₁, S.gA γ V₁ (vel γ) t = 0) ∧
    (∀ t ∈ Icc t₁ b, S.gA γ V₂ (vel γ) t = 0) ∧
    V₀ a = 0 ∧ V₀ t₀ = V₁ t₀ ∧ V₁ t₁ = V₂ t₁ ∧ V₂ b = 0 ∧
    S.indexForm γ V₀ a t₀ + S.indexForm γ V₁ t₀ t₁ + S.indexForm γ V₂ t₁ b < 0 ∧
    (∀ s : ℝ, S.radialVar γ V₀ s a = γ a ∧ S.radialVar γ V₀ s t₀ = S.radialVar γ V₁ s t₀ ∧
      S.radialVar γ V₁ s t₁ = S.radialVar γ V₂ s t₁ ∧ S.radialVar γ V₂ s b = γ b) ∧
    (∃ δ > (0 : ℝ), ∃ Λ₁ : ℝ → ℝ,
      (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun σ => S.properTimeC2 (S.radialSlice γ V₀ σ) a t₀ +
        S.properTimeC2 (S.radialSlice γ V₁ σ) t₀ t₁ + S.properTimeC2 (S.radialSlice γ V₂ σ) t₁ b)
        (Λ₁ s) s) ∧
      S.properTimeC2 (S.radialSlice γ V₀ 0) a t₀ + S.properTimeC2 (S.radialSlice γ V₁ 0) t₀ t₁ +
        S.properTimeC2 (S.radialSlice γ V₂ 0) t₁ b = b - a ∧
      Λ₁ 0 = 0 ∧
      HasDerivAt Λ₁
        (-(S.indexForm γ V₀ a t₀ + S.indexForm γ V₁ t₀ t₁ + S.indexForm γ V₂ t₁ b)) 0) ∧
    ∃ ε > (0 : ℝ), ∀ s : ℝ, s ≠ 0 → |s| < ε →
      S.IsFutureTimelikeC1On (S.radialSlice γ V₀ s) a t₀ ∧
      S.IsFutureTimelikeC1On (S.radialSlice γ V₁ s) t₀ t₁ ∧
      S.IsFutureTimelikeC1On (S.radialSlice γ V₂ s) t₁ b ∧
      b - a < S.properTimeC2 (S.radialSlice γ V₀ s) a t₀ +
        S.properTimeC2 (S.radialSlice γ V₁ s) t₀ t₁ + S.properTimeC2 (S.radialSlice γ V₂ s) t₁ b

/-- **§5 main root**: for any actual `C²` space-time, any actual geodesic, a unit future-timelike
closed segment `[a,b] ⊆ I` and an actual conjugate pair `a ≤ t₀ < t₁ < b` (the first piece may be
degenerate, `a = t₀`), there are three actual radial pieces `σ_k = radialSlice γ V_k s`,
`τ = (a, t₀, t₁, b)`, each `C¹` future timelike, from `γ a` to `γ b`, with strictly equal
junctions and total proper time `> b − a` (piecewise `C¹` only). -/
def ConjugateLonger : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (a b t₀ t₁ : ℝ),
    S.IsSpacetimeGeodesic γ I → Icc a b ⊆ I → a ≤ t₀ → t₁ < b →
    S.IsConjugateAlong γ I t₀ t₁ →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1) →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    PiecewiseLongerProps S γ I a t₀ t₁ b

end SG24Spec

end SingularityLab.Geometry


