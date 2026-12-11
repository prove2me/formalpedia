-- Prove2me | Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
-- name    : SingularityLab_C2Context_Geometry_C2SpacetimeDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:09:22.150183+00:00
-- url     : https://prove2.me/theorems/45536d34-5a62-5869-ac64-f4cdec545a11
-- title:
--   A global C² Lorentz spacetime and actual maximal affine geodesics
-- statement:
--   The spacetime object consists of the actual chartwise C² Lorentz metric, its overlap compatibility and its chartwise continuous timelike fields selecting a common future cone. Their overlap condition identifies the time orientation; it does not assert equality of the chosen vectors across charts. Chart metric readings and transition charts are derived from that same object.
--
--   An affine spacetime geodesic satisfies the actual coordinate equation in every legal chart on its parameter domain. Maximality is the source's extension condition for that same curve and domain; the domain is retained as a variable set rather than fixed to the whole real line.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2SpacetimeDefs.lean, retained declarations within lines 43–105. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2SpacetimeDefs.lean#L43-L105. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Geometry/C2SpacetimeDefs.lean#L43-L105 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Actual `C²` Lorentz space-time** on a smooth atlas.  Only chart metrics (exactly `C²`, domain
`e.target`), their overlap compatibility under the actual transition derivative, and a chartwise
time orientation are data. -/
structure LorentzSpacetimeC2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type*) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))] where
  /-- the actual `C²` metric read in an atlas chart -/
  metric : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → LorentzMetricC2 E
  domain : ∀ e he, (metric e he).U = e.target
  /-- compatibility on overlaps with the actual transition derivative -/
  compat : ∀ e he e' he', ∀ y ∈ (transition e e').source,
    (metric e he).g y =
      LorentzMetricC2.ChartMapC3.pullForm ((metric e' he').g (transition e e' y))
        (fderiv ℝ (transition e e') y)
  /-- time orientation read in a chart -/
  timeField : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E
  timeField_timelike : ∀ e he, ∀ y ∈ e.target,
    (metric e he).g y (timeField e he y) (timeField e he y) < 0
  timeField_cont : ∀ e he, ContinuousOn (timeField e he) e.target
  timeField_compat : ∀ e he e' he', ∀ y ∈ (transition e e').source,
    (metric e' he').g (transition e e' y) (timeField e' he' (transition e e' y))
      (fderiv ℝ (transition e e') y (timeField e he y)) < 0

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

/-- (Input construction.)  A smooth atlas transition, lowered to the SG-18 `C³` coordinate map
into the target chart's actual `C²` metric. -/
noncomputable def transitionChart {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) : (S.metric e' he').ChartMapC3 where
  V := (transition e e').source
  isOpen_V := (transition e e').open_source
  φ := transition e e'
  c3 := (transition_contDiffOn he he').1.of_le (WithTop.coe_le_coe.2 le_top)
  maps := fun y hy => by rw [S.domain]; exact ((transition e e').map_source hy).1
  invertible := fun _ hy => transition_isInvertible he he' hy

/-- **Space-time geodesic** of the actual `C²` space-time: `I` is a nonempty open connected
parameter set and near every parameter there are an atlas chart and a parameter interval on which
the curve stays in the chart and its chart reading is an actual geodesic of that chart's `C²`
metric. -/
def IsSpacetimeGeodesic (γ : ℝ → X) (I : Set ℝ) : Prop :=
  IsOpen I ∧ IsPreconnected I ∧ I.Nonempty ∧
    ∀ t ∈ I, ∃ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (K : Set ℝ), t ∈ K ∧ K ⊆ I ∧
      (∀ s ∈ K, γ s ∈ e.source) ∧ (S.metric e he).IsGeodesic (fun s => e (γ s)) K

/-- The actual `C²` metric read in the preferred chart at `x`. -/
noncomputable def met (x : X) : LorentzMetricC2 E := S.metric (chartAt E x) (chart_mem_atlas E x)

/-- Metric pairing along `γ` of fields given in preferred charts (velocity norm:
`S.gA γ (vel γ) (vel γ) t`). -/
noncomputable def gA (γ : ℝ → X) (V W : ℝ → E) (t : ℝ) : ℝ :=
  (S.met (γ t)).g (chartAt E (γ t) (γ t)) (V t) (W t)

/-- **Maximal space-time geodesic** (same affine parameter): no space-time geodesic on a larger
parameter set extends it.  Maximality is relative to the whole of `X`. -/
def IsMaximalSpacetimeGeodesic (γ : ℝ → X) (I : Set ℝ) : Prop :=
  S.IsSpacetimeGeodesic γ I ∧ ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → I ⊆ J →
    EqOn γ γ' I → J ⊆ I

end LorentzSpacetimeC2

end SingularityLab.Geometry


