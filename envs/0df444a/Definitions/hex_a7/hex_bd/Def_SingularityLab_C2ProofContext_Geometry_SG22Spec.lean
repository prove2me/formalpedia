-- Prove2me | Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
-- name    : SingularityLab_C2ProofContext_Geometry_SG22Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:27:44.545468+00:00
-- url     : https://prove2.me/theorems/a7bddafe-8077-5ca8-80b6-8261ec45c976
-- title:
--   Singularity Theorems II: SG22Spec construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.SG22Spec`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.SG22Spec.CompactSegment`, `SingularityLab.Geometry.SG22Spec.EndpointProps`, `SingularityLab.Geometry.SG22Spec.FamilyProps`, `SingularityLab.Geometry.SG22Spec.RealizationProps`, `SingularityLab.Geometry.SG22Spec.VariationProps`, `SingularityLab.Geometry.SG22Spec.jacPath`, `SingularityLab.Geometry.SG22Spec.z0`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG22Spec.lean, retained whole commands within lines 48–197. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG22Spec.lean#L48-L197. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs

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
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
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

namespace SG22Spec

open ContinuousLinearMap Filter Topology Set Manifold



section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- The initial chart datum of `γ` at `t₀` in the preferred chart `e₀ = chartAt (γ t₀)`:
`z₀ = (x₀, v₀)`, `x₀ = e₀ (γ t₀)`, `v₀ = (e₀ ∘ γ)′(t₀)`. -/
noncomputable def z0 (γ : ℝ → X) (t₀ : ℝ) : E × E :=
  (chartAt E (γ t₀) (γ t₀), deriv (fun t => chartAt E (γ t₀) (γ t)) t₀)

/-- The exact affine initial path realizing a given field `J₀`:
`s ↦ (x₀ + s j, v₀ + s (p − Γ₀(x₀)(v₀, j)))`, `j = J₀ t₀`, `p = D_t J₀ (t₀)`. -/
noncomputable def jacPath (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (t₀ : ℝ) (J₀ : ℝ → E)
    (s : ℝ) : E × E :=
  ((z0 γ t₀).1 + s • J₀ t₀,
    (z0 γ t₀).2 + s • (S.covDA γ J₀ t₀ - (S.met (γ t₀)).Γ (z0 γ t₀).1 (z0 γ t₀).2 (J₀ t₀)))

/-- §3 **common family on the compact segment**, for one given `C`, `V`, `J = Ioo L R`:
(1) `L < a`, `b < R`, `J ⊆ I`; `V` open in `e₀.target × E` with `z₀ ∈ V`; every slice `C z` is an
actual space-time geodesic on the whole `J`, starting at `e₀.symm z.1` with `e₀`-phase `z`
(equivalently velocity `z.2` transported by the actual `trD`), and near `t₀` (uniformly) all
slices stay in `e₀.source`; (2) the central slice is `γ` with the same velocity on `J`;
(3) `(t,z) ↦ C z t` is continuous on `J × V`, in every atlas output chart the actual phase
reading is jointly `C¹` near every point of `J × V` mapped into its source, and readings in two
charts are related by the actual transition and its derivative; (4) in every atlas output chart
the reading solves the actual spray, its initial-value derivative is an actual Fréchet
derivative and satisfies the actual first variation equation `Y′h = DG(·)(Yh)`. -/
def FamilyProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (a b t₀ L R : ℝ)
    (V : Set (E × E)) (C : E × E → ℝ → X) : Prop :=
  L < a ∧ b < R ∧ Ioo L R ⊆ I ∧
  IsOpen V ∧ V ⊆ (chartAt E (γ t₀)).target ×ˢ (univ : Set E) ∧ z0 γ t₀ ∈ V ∧
  (∀ z ∈ V, S.IsSpacetimeGeodesic (C z) (Ioo L R) ∧
    C z t₀ = (chartAt E (γ t₀)).symm z.1 ∧
    phaseRead (chartAt E (γ t₀)) C z t₀ = z ∧
    vel (E := E) (C z) t₀ = trD (chartAt E (γ t₀)) (chartAt E (C z t₀)) (C z t₀) z.2) ∧
  (∃ η > (0 : ℝ), Ioo (t₀ - η) (t₀ + η) ⊆ Ioo L R ∧
    ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - η) (t₀ + η), C z t ∈ (chartAt E (γ t₀)).source) ∧
  (∀ t ∈ Ioo L R, C (z0 γ t₀) t = γ t ∧ vel (E := E) (C (z0 γ t₀)) t = vel γ t) ∧
  ContinuousOn (fun p : ℝ × (E × E) => C p.2 p.1) (Ioo L R ×ˢ V) ∧
  (∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X →
    ∀ p ∈ Ioo L R ×ˢ V, C p.2 p.1 ∈ e.source →
      ContDiffAt ℝ 1 (fun q : ℝ × (E × E) => phaseRead e C q.2 q.1) p) ∧
  (∀ (e e' : OpenPartialHomeomorph X E), e ∈ atlas E X → e' ∈ atlas E X →
    ∀ p ∈ Ioo L R ×ˢ V, C p.2 p.1 ∈ e.source → C p.2 p.1 ∈ e'.source →
      phaseRead e' C p.2 p.1 = (transition e e' (phaseRead e C p.2 p.1).1,
        fderiv ℝ (transition e e') (phaseRead e C p.2 p.1).1 (phaseRead e C p.2 p.1).2)) ∧
  (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ p ∈ Ioo L R ×ˢ V,
    C p.2 p.1 ∈ e.source →
      HasDerivAt (fun τ => phaseRead e C p.2 τ)
        ((S.metric e he).geodesicField (phaseRead e C p.2 p.1)) p.1 ∧
      HasFDerivAt (fun q => phaseRead e C q p.1)
        (fderiv ℝ (fun q => phaseRead e C q p.1) p.2) p.2 ∧
      ∀ h : E × E, HasDerivAt (fun τ => fderiv ℝ (fun q => phaseRead e C q τ) p.2 h)
        (fderiv ℝ (S.metric e he).geodesicField (phaseRead e C p.2 p.1)
          (fderiv ℝ (fun q => phaseRead e C q p.1) p.2 h)) p.1)

/-- §4.1 **whole-`J` actual variations of the same `C`**: for every `C¹` initial path `zc` into
`V` with `zc 0 = z₀`, the family `F s = C (zc s)` consists of actual geodesics on the whole `J`,
is jointly `C¹` in `(s,t)` in every output chart, its actual variation field `varField F` is an
SG-20 Jacobi field along `γ` on the whole `J` with initial data `j`, `w + Γ₀(x₀)(v₀,j)`
(`zc′ 0 = (j,w)`), and in every output chart its reading and that of its actual covariant
derivative are the actual initial-value derivative `(W,Z)` of the phase reading of the same `C`
and `Z + Γ(x,v)(W)`. -/
def VariationProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (_I : Set ℝ) (_a _b t₀ L R : ℝ)
    (V : Set (E × E)) (C : E × E → ℝ → X) : Prop :=
  ∀ (zc : ℝ → E × E) (δ : ℝ), 0 < δ → (∀ s ∈ Ioo (-δ) δ, zc s ∈ V) →
    ContDiffOn ℝ 1 zc (Ioo (-δ) δ) → zc 0 = z0 γ t₀ →
    (∀ s ∈ Ioo (-δ) δ, S.IsSpacetimeGeodesic (C (zc s)) (Ioo L R)) ∧
    (∀ t ∈ Ioo L R, C (zc 0) t = γ t) ∧
    (∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X →
      ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo L R, C (zc s) t ∈ e.source →
        ContDiffAt ℝ 1 (fun q : ℝ × ℝ => phaseRead e (fun r => C (zc r)) q.1 q.2) (s, t)) ∧
    S.IsJacobiAlong γ (varField fun s => C (zc s)) (Ioo L R) ∧
    varField (E := E) (fun s => C (zc s)) t₀ = (deriv zc 0).1 ∧
    S.covDA γ (varField fun s => C (zc s)) t₀ =
      (deriv zc 0).2 + (S.met (γ t₀)).Γ (z0 γ t₀).1 (z0 γ t₀).2 (deriv zc 0).1 ∧
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ t ∈ Ioo L R, γ t ∈ e.source →
      HasDerivAt (fun s => phaseRead e C (zc s) t)
        (fderiv ℝ (fun q => phaseRead e C q t) (z0 γ t₀) (deriv zc 0)) 0 ∧
      rep e γ (varField fun s => C (zc s)) t =
        (fderiv ℝ (fun q => phaseRead e C q t) (z0 γ t₀) (deriv zc 0)).1 ∧
      rep e γ (S.covDA γ (varField fun s => C (zc s))) t =
        (fderiv ℝ (fun q => phaseRead e C q t) (z0 γ t₀) (deriv zc 0)).2 +
          (S.metric e he).Γ (e (γ t)) (deriv (fun τ => e (γ τ)) t)
            (fderiv ℝ (fun q => phaseRead e C q t) (z0 γ t₀) (deriv zc 0)).1

/-- §4.2 **whole-`J` realization of any given Jacobi field by the same `C`** along the exact
affine path `jacPath`: all slices `|s| < δ` lie in `V` and are actual geodesics on the whole
`J`, start at the prescribed `e₀`-phase, the central slice is `γ`, and the actual variation field
and its actual covariant derivative equal `J₀` and `D_tJ₀` on the whole `J` (both endpoints of
`[a,b]` included). -/
def RealizationProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (_a _b t₀ L R : ℝ)
    (V : Set (E × E)) (C : E × E → ℝ → X) : Prop :=
  ∀ J₀ : ℝ → E, S.IsJacobiAlong γ J₀ I →
    ∃ δ > (0 : ℝ),
      (∀ s ∈ Ioo (-δ) δ, jacPath S γ t₀ J₀ s ∈ V) ∧
      (∀ s ∈ Ioo (-δ) δ, S.IsSpacetimeGeodesic (C (jacPath S γ t₀ J₀ s)) (Ioo L R)) ∧
      (∀ s ∈ Ioo (-δ) δ,
        phaseRead (chartAt E (γ t₀)) C (jacPath S γ t₀ J₀ s) t₀ = jacPath S γ t₀ J₀ s) ∧
      (∀ t ∈ Ioo L R, C (jacPath S γ t₀ J₀ 0) t = γ t) ∧
      S.IsJacobiAlong γ (varField fun s => C (jacPath S γ t₀ J₀ s)) (Ioo L R) ∧
      ∀ t ∈ Ioo L R, varField (fun s => C (jacPath S γ t₀ J₀ s)) t = J₀ t ∧
        S.covDA γ (varField fun s => C (jacPath S γ t₀ J₀ s)) t = S.covDA γ J₀ t

/-- §5 **actual endpoint maps of the same `C`**: for every initial direction `h` there is an
actual Jacobi field with data `(h.1, h.2 + Γ₀(x₀)(v₀,h.1))`; for any atlas charts `e_a ∋ γ a`,
`e_b ∋ γ b` there is an open `V′ ∋ z₀` inside `V` on which `End z = (e_a(C z a), e_b(C z b))`
and `EndPhase z = (phaseRead e_a C z a, phaseRead e_b C z b)` are defined and `C¹`, with actual
Fréchet derivatives at `z₀` whose value on `h` is the chart reading of any such Jacobi field
(position) and of its actual covariant derivative minus the output-chart Christoffel term
(velocity); in particular for a given field `J₀` with `h = (J₀ t₀, D_tJ₀(t₀) − Γ₀(v₀, J₀ t₀))`. -/
def EndpointProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (a b t₀ L R : ℝ)
    (V : Set (E × E)) (C : E × E → ℝ → X) : Prop :=
  (∀ h : E × E, ∃ Jh : ℝ → E, S.IsJacobiAlong γ Jh I ∧ Jh t₀ = h.1 ∧
    S.covDA γ Jh t₀ = h.2 + (S.met (γ t₀)).Γ (z0 γ t₀).1 (z0 γ t₀).2 h.1) ∧
  ∀ (ea : OpenPartialHomeomorph X E) (hea : ea ∈ atlas E X) (eb : OpenPartialHomeomorph X E)
    (heb : eb ∈ atlas E X), γ a ∈ ea.source → γ b ∈ eb.source →
    ∃ V' : Set (E × E), IsOpen V' ∧ z0 γ t₀ ∈ V' ∧ V' ⊆ V ∧
      (∀ z ∈ V', C z a ∈ ea.source ∧ C z b ∈ eb.source) ∧
      ContDiffOn ℝ 1 (fun z => (ea (C z a), eb (C z b))) V' ∧
      ContDiffOn ℝ 1 (fun z => (phaseRead ea C z a, phaseRead eb C z b)) V' ∧
      HasFDerivAt (fun z => (ea (C z a), eb (C z b)))
        (fderiv ℝ (fun z => (ea (C z a), eb (C z b))) (z0 γ t₀)) (z0 γ t₀) ∧
      HasFDerivAt (fun z => (phaseRead ea C z a, phaseRead eb C z b))
        (fderiv ℝ (fun z => (phaseRead ea C z a, phaseRead eb C z b)) (z0 γ t₀)) (z0 γ t₀) ∧
      (∀ (h : E × E) (Jh : ℝ → E), S.IsJacobiAlong γ Jh (Ioo L R) → Jh t₀ = h.1 →
        S.covDA γ Jh t₀ = h.2 + (S.met (γ t₀)).Γ (z0 γ t₀).1 (z0 γ t₀).2 h.1 →
        fderiv ℝ (fun z => (ea (C z a), eb (C z b))) (z0 γ t₀) h =
          (rep ea γ Jh a, rep eb γ Jh b) ∧
        fderiv ℝ (fun z => (phaseRead ea C z a, phaseRead eb C z b)) (z0 γ t₀) h =
          ((rep ea γ Jh a, rep ea γ (S.covDA γ Jh) a -
              (S.metric ea hea).Γ (ea (γ a)) (deriv (fun τ => ea (γ τ)) a) (rep ea γ Jh a)),
            (rep eb γ Jh b, rep eb γ (S.covDA γ Jh) b -
              (S.metric eb heb).Γ (eb (γ b)) (deriv (fun τ => eb (γ τ)) b) (rep eb γ Jh b)))) ∧
      ∀ J₀ : ℝ → E, S.IsJacobiAlong γ J₀ I →
        fderiv ℝ (fun z => (ea (C z a), eb (C z b))) (z0 γ t₀)
            (J₀ t₀, S.covDA γ J₀ t₀ - (S.met (γ t₀)).Γ (z0 γ t₀).1 (z0 γ t₀).2 (J₀ t₀)) =
          (rep ea γ J₀ a, rep eb γ J₀ b) ∧
        fderiv ℝ (fun z => (phaseRead ea C z a, phaseRead eb C z b)) (z0 γ t₀)
            (J₀ t₀, S.covDA γ J₀ t₀ - (S.met (γ t₀)).Γ (z0 γ t₀).1 (z0 γ t₀).2 (J₀ t₀)) =
          ((rep ea γ J₀ a, rep ea γ (S.covDA γ J₀) a -
              (S.metric ea hea).Γ (ea (γ a)) (deriv (fun τ => ea (γ τ)) a) (rep ea γ J₀ a)),
            (rep eb γ J₀ b, rep eb γ (S.covDA γ J₀) b -
              (S.metric eb heb).Γ (eb (γ b)) (deriv (fun τ => eb (γ τ)) b) (rep eb γ J₀ b)))

/-- §3–§5 **main target**: for any actual `C²` space-time, any space-time geodesic `γ` on `I`,
any `a ≤ b` with `[a,b] ⊆ I` and any `t₀ ∈ [a,b]` there are one common open interval
`J = Ioo L R ⊇ [a,b]`, one common open set `V` of initial data and one family `C` satisfying
all four blocks. -/
def CompactSegment (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ) (a b t₀ : ℝ), S.IsSpacetimeGeodesic γ I → a ≤ b → Icc a b ⊆ I →
    t₀ ∈ Icc a b →
    ∃ (L R : ℝ) (V : Set (E × E)) (C : E × E → ℝ → X),
      FamilyProps S γ I a b t₀ L R V C ∧ VariationProps S γ I a b t₀ L R V C ∧
      RealizationProps S γ I a b t₀ L R V C ∧ EndpointProps S γ I a b t₀ L R V C

end General



section Control

open TwoChart









end Control

section Half

open HalfSpace



end Half

end SG22Spec

end SingularityLab.Geometry


