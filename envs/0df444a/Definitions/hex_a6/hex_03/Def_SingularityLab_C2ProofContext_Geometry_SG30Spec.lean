-- Prove2me | Definitions.hex_a6.hex_03.Def_SingularityLab_C2ProofContext_Geometry_SG30Spec
-- name    : SingularityLab_C2ProofContext_Geometry_SG30Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:38:09.021023+00:00
-- url     : https://prove2.me/theorems/a603962c-ebc1-5912-b7d2-fbd17b37527d
-- title:
--   Singularity Theorems II: SG30Spec construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.SG30Spec`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.SG30Spec.CausalConjugateLongerIn`, `SingularityLab.Geometry.SG30Spec.ConjugateScaleProps`, `SingularityLab.Geometry.SG30Spec.FamilyStayIn`, `SingularityLab.Geometry.SG30Spec.MaximalCausalNoInteriorConjugate`, `SingularityLab.Geometry.SG30Spec.NullConjugateLongerIn`, `SingularityLab.Geometry.SG30Spec.PW3Props`, `SingularityLab.Geometry.SG30Spec.UnitTLConjugateLongerIn`, `SingularityLab.Geometry.SG30Spec.pw3`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG30Spec.lean, retained whole commands within lines 51–136. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG30Spec.lean#L51-L136. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_f2.hex_f6.Def_SingularityLab_C2ProofContext_Geometry_SG25Spec
import Definitions.hex_1e.hex_47.Def_SingularityLab_C2ProofContext_Geometry_SG29Reparam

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
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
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

namespace SG30Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec SG29Spec SG29RSpec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- (Construction) §3 the three-piece curve. -/
noncomputable def pw3 (σ₀ σ₁ σ₂ : ℝ → X) (t₀ t₁ : ℝ) : ℝ → X :=
  fun t => if t ≤ t₀ then σ₀ t else if t ≤ t₁ then σ₁ t else σ₂ t

/-- §3 **actual three-piece joining on the original interval**. -/
def PW3Props (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (σ₀ σ₁ σ₂ : ℝ → X) (a t₀ t₁ b : ℝ), a ≤ t₀ → t₀ < t₁ → t₁ < b →
    S.IsFutureTimelikeC1On σ₀ a t₀ → S.IsFutureTimelikeC1On σ₁ t₀ t₁ →
    S.IsFutureTimelikeC1On σ₂ t₁ b → σ₀ t₀ = σ₁ t₀ → σ₁ t₁ = σ₂ t₁ →
    S.IsPWFutureTimelikeC2 (pw3 σ₀ σ₁ σ₂ t₀ t₁) a b ∧
    S.IsPWFutureCausalC2 (pw3 σ₀ σ₁ σ₂ t₀ t₁) a b ∧
    pw3 σ₀ σ₁ σ₂ t₀ t₁ a = σ₀ a ∧ pw3 σ₀ σ₁ σ₂ t₀ t₁ b = σ₂ b ∧
    EqOn (pw3 σ₀ σ₁ σ₂ t₀ t₁) σ₀ (Icc a t₀) ∧ EqOn (pw3 σ₀ σ₁ σ₂ t₀ t₁) σ₁ (Icc t₀ t₁) ∧
    EqOn (pw3 σ₀ σ₁ σ₂ t₀ t₁) σ₂ (Icc t₁ b) ∧
    S.properTimeC2 (pw3 σ₀ σ₁ σ₂ t₀ t₁) a b
      = S.properTimeC2 σ₀ a t₀ + S.properTimeC2 σ₁ t₀ t₁ + S.properTimeC2 σ₂ t₁ b ∧
    0 < S.properTimeC2 σ₁ t₀ t₁ ∧ 0 ≤ S.properTimeC2 σ₀ a t₀ ∧ 0 ≤ S.properTimeC2 σ₂ t₁ b

variable (X) in
/-- §4 **one common small parameter on the compact segment, inside an arbitrary open `C`**. -/
def FamilyStayIn : Prop :=
  ∀ (C : Set X) (F : ℝ → ℝ → X) (η L R a b : ℝ), IsOpen C → 0 < η → L < a → a ≤ b → b < R →
    ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioo (-η) η ×ˢ Ioo L R) →
    (∀ t ∈ Icc a b, F 0 t ∈ C) →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc a b, F s t ∈ C

/-- §6 **positive-multiple parameter bridge** of actual `C²` geodesics, Jacobi fields, covariant
derivatives along the curve and point-point conjugacy: `γ̂(s) = γ(l s)`, `Ĵ(s) = J(l s)`. -/
def ConjugateScaleProps (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ), 0 < l → S.IsSpacetimeGeodesic γ I →
    S.IsSpacetimeGeodesic (fun s => γ (l * s)) ((fun s => l * s) ⁻¹' I) ∧
    (∀ (J : ℝ → E) (s : ℝ),
      S.covDA (fun r => γ (l * r)) (fun r => J (l * r)) s = l • S.covDA γ J (l * s)) ∧
    (∀ J : ℝ → E, S.IsJacobiAlong γ J I →
      S.IsJacobiAlong (fun r => γ (l * r)) (fun r => J (l * r)) ((fun s => l * s) ⁻¹' I)) ∧
    (∀ a b : ℝ, S.IsConjugateAlong γ I a b →
      S.IsConjugateAlong (fun s => γ (l * s)) ((fun s => l * s) ⁻¹' I) (a / l) (b / l))

/-- §5 **unit timelike constructive root** (no maximality hypothesis). -/
def UnitTLConjugateLongerIn (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (γ : ℝ → X) (I : Set ℝ) (a b t₀ t₁ : ℝ),
    S.IsSpacetimeGeodesic γ I → Icc a b ⊆ I → a ≤ t₀ → t₁ < b →
    S.IsConjugateAlong γ I t₀ t₁ →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1) →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    (∀ t ∈ Icc a b, γ t ∈ C) →
    ∃ d : ℝ → X,
      S.IsPWFutureTimelikeC2 d a b ∧ S.IsPWFutureCausalC2 d a b ∧
      d a = γ a ∧ d b = γ b ∧ (∀ t ∈ Icc a b, d t ∈ C) ∧
      S.properTimeC2 γ a b = b - a ∧ S.properTimeC2 γ a b < S.properTimeC2 d a b

/-- §5 **null constructive root** (no maximality hypothesis): the original length is `0`, the
competitor's actual length is strictly positive. -/
def NullConjugateLongerIn (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (γ : ℝ → X) (I : Set ℝ) (a b t₀ t₁ : ℝ),
    S.IsSpacetimeGeodesic γ I → Icc a b ⊆ I → a ≤ t₀ → t₁ < b →
    S.IsConjugateAlong γ I t₀ t₁ →
    vel (E := E) γ t₀ ≠ 0 → S.gA γ (vel γ) (vel γ) t₀ = 0 →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    (∀ t ∈ Icc a b, γ t ∈ C) →
    ∃ d : ℝ → X,
      S.IsPWFutureTimelikeC2 d a b ∧ S.IsPWFutureCausalC2 d a b ∧
      d a = γ a ∧ d b = γ b ∧ (∀ t ∈ Icc a b, d t ∈ C) ∧
      S.properTimeC2 γ a b = 0 ∧ 0 < S.properTimeC2 d a b

/-- §6 **full-speed causal constructive root** (any nonzero future causal affine speed; no
maximality hypothesis). -/
def CausalConjugateLongerIn (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (γ : ℝ → X) (I : Set ℝ) (a b t₀ t₁ : ℝ),
    S.IsSpacetimeGeodesic γ I → Icc a b ⊆ I → S.CCPiece γ a b → a ≤ t₀ → t₁ < b →
    S.IsConjugateAlong γ I t₀ t₁ →
    (∀ t ∈ Icc a b, γ t ∈ C) →
    ∃ d : ℝ → X,
      S.IsPWFutureTimelikeC2 d a b ∧ S.IsPWFutureCausalC2 d a b ∧
      d a = γ a ∧ d b = γ b ∧ (∀ t ∈ Icc a b, d t ∈ C) ∧
      S.properTimeC2 γ a b < S.properTimeC2 d a b

/-- §1 **length maximality in an arbitrary open `C` forbids strict interior conjugacy**. -/
def MaximalCausalNoInteriorConjugate (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (γ : ℝ → X) (I : Set ℝ) (a b : ℝ),
    S.IsSpacetimeGeodesic γ I → Icc a b ⊆ I → S.CCPiece γ a b → LengthMaxIn S C γ a b →
    ∀ t₀ t₁ : ℝ, a ≤ t₀ → t₀ < t₁ → t₁ < b → ¬ S.IsConjugateAlong γ I t₀ t₁





end SG30Spec

end SingularityLab.Geometry


