-- Prove2me | Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
-- name    : SingularityLab_C2ProofContext_Geometry_C2FlowDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:24:05.059434+00:00
-- url     : https://prove2.me/theorems/36e9c224-f3ed-54fa-b009-3958125c7856
-- title:
--   Singularity Theorems II: C2FlowDefs construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.C2FlowDefs`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow`, `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.c1`, `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.casesOn`, `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.init`, `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.isOpen`, `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.mem`, `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.mk`, `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.ode`, `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.pos`, `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.rec`, `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.recOn`, `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.subset`, `SingularityLab.Geometry.LorentzMetricC2.phaseDom`, `SingularityLab.Geometry.initDeriv`, `SingularityLab.Geometry.phaseCurve`, `SingularityLab.Geometry.phaseRead`, `SingularityLab.Geometry.varPos`, `SingularityLab.Geometry.varVel`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2FlowDefs.lean, retained whole commands within lines 40–82. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2FlowDefs.lean#L40-L82. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs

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

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

/-- The actual phase domain `W = U × E` of the spray. -/
def phaseDom : Set (E × E) := M.U ×ˢ (univ : Set E)

/-- **Local `C¹` phase solution family** of the actual spray on the common box
`Ioo (t₀−ε) (t₀+ε) ×ˢ V`: only the initial value, the values in `W`, the actual spray equation in
time and the common `C¹` regularity of the full phase map. -/
structure IsC1PhaseFlow (t₀ ε : ℝ) (V : Set (E × E)) (Φ : ℝ × (E × E) → E × E) : Prop where
  pos : 0 < ε
  isOpen : IsOpen V
  subset : V ⊆ M.phaseDom
  init : ∀ z ∈ V, Φ (t₀, z) = z
  mem : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), Φ (t, z) ∈ M.phaseDom
  ode : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
    HasDerivAt (fun τ => Φ (τ, z)) (M.geodesicField (Φ (t, z))) t
  c1 : ContDiffOn ℝ 1 Φ (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V)

end LorentzMetricC2

/-- The actual initial-value derivative `Y(t,z) = fderiv (q ↦ Φ(t,q)) z` of the same `Φ`. -/
noncomputable def initDeriv (Φ : ℝ × (E × E) → E × E) (t : ℝ) (z : E × E) :
    E × E →L[ℝ] E × E :=
  fderiv ℝ (fun q => Φ (t, q)) z

/-- Actual parameter derivative of the positions `s ↦ (Φ(t, zc s)).1` at `s = 0`. -/
noncomputable def varPos (Φ : ℝ × (E × E) → E × E) (zc : ℝ → E × E) (t : ℝ) : E :=
  deriv (fun s => (Φ (t, zc s)).1) 0

/-- Actual parameter derivative of the velocities `s ↦ (Φ(t, zc s)).2` at `s = 0`. -/
noncomputable def varVel (Φ : ℝ × (E × E) → E × E) (zc : ℝ → E × E) (t : ℝ) : E :=
  deriv (fun s => (Φ (t, zc s)).2) 0

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- The actual `X`-valued curve of a chart phase flow: `t ↦ e.symm (Φ(t,z)).1`. -/
noncomputable def phaseCurve (e : OpenPartialHomeomorph X E) (Φ : ℝ × (E × E) → E × E)
    (z : E × E) (t : ℝ) : X :=
  e.symm (Φ (t, z)).1

/-- The actual phase reading in the output chart `e'` of a family of curves `C q`:
`(e'(C q t), (e' ∘ C q)'(t))`. -/
noncomputable def phaseRead {P : Type*} (e' : OpenPartialHomeomorph X E) (C : P → ℝ → X) (q : P)
    (t : ℝ) : E × E :=
  (e' (C q t), deriv (fun τ => e' (C q τ)) t)



end SingularityLab.Geometry


