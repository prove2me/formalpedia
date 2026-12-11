-- Prove2me | Definitions.hex_c8.hex_72.Def_SingularityLab_C2Context_Geometry_C2DirectionSphereBundle
-- name    : SingularityLab_C2Context_Geometry_C2DirectionSphereBundle
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:25:41.878672+00:00
-- url     : https://prove2.me/theorems/c872a997-8c8b-5304-adbd-f573062274e7
-- title:
--   The actual bundle of normalized chart directions
-- statement:
--   Over the charted carrier, normalized real tangent-coordinate directions form a unit-sphere fiber. The bundle core and its local trivializations use the actual renormalized tangent transition maps.
--
--   The retained coordinate identity and continuity proof supply the local transition data for that same total space.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2DirectionSphereBundle.lean, retained declarations within lines 25–96. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2DirectionSphereBundle.lean#L25-L96. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_c5.hex_31.Def_SingularityLab_C2Context_Geometry_C2NullDirectionTransition




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

abbrev C2DirectionSphere (E : Type*) [NormedAddCommGroup E] := {v : E // ‖v‖ = 1}

/-- Off the actual chart overlap the unused coordinate-change function is extended by the
identity.  No continuity there is required by `FiberBundleCore`. -/
noncomputable def c2DirectionSphereCoordChange
    (e e' : atlas E X) (x : X) (v : C2DirectionSphere E) : C2DirectionSphere E := by
  classical
  exact if hx : x ∈ e.1.source ∧ x ∈ e'.1.source then
    c2UnitSphereChartHomeomorph e.2 e'.2 hx.1 hx.2 v
  else v

theorem c2DirectionSphereCoordChange_val
    (e e' : atlas E X) {x : X} (hx : x ∈ e.1.source) (hx' : x ∈ e'.1.source)
    (v : C2DirectionSphere E) :
    (c2DirectionSphereCoordChange e e' x v : E) =
      c2UnitChartTransport e.1 e'.1 x v := by
  classical
  unfold c2DirectionSphereCoordChange
  rw [dif_pos ⟨hx, hx'⟩]
  rfl

theorem continuousOn_c2DirectionSphereCoordChange (e e' : atlas E X) :
    ContinuousOn (fun p : X × C2DirectionSphere E =>
      c2DirectionSphereCoordChange e e' p.1 p.2)
      ((e.1.source ∩ e'.1.source) ×ˢ univ) := by
  let D : Set (X × C2DirectionSphere E) := (e.1.source ∩ e'.1.source) ×ˢ univ
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply Continuous.subtype_mk
  change Continuous (fun p : D =>
    (c2DirectionSphereCoordChange e e' p.1.1 p.1.2 : E))
  have heq : (fun p : D => (c2DirectionSphereCoordChange e e' p.1.1 p.1.2 : E)) =
      (fun p : D => c2UnitChartTransport e.1 e'.1 p.1.1 p.1.2) := by
    funext p
    exact c2DirectionSphereCoordChange_val e e' p.2.1.1 p.2.1.2 p.1.2
  rw [heq]
  apply continuous_iff_continuousAt.mpr
  intro p
  have hv : (p.1.2 : E) ≠ 0 :=
    ne_zero_of_norm_ne_zero (by rw [p.1.2.2]; exact one_ne_zero)
  have hpair : ContinuousAt (fun q : D => (q.1.1, (q.1.2 : E))) p :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
  exact (continuousAt_c2UnitChartTransport e.2 e'.2 p.2.1.1 p.2.1.2 hv).comp_of_eq hpair rfl

/-- The genuine positive-ray direction bundle, with actual atlas transport. -/
noncomputable def c2DirectionSphereCore :
    FiberBundleCore (atlas E X) X (C2DirectionSphere E) where
  baseSet e := e.1.source
  isOpen_baseSet e := e.1.open_source
  indexAt x := ⟨chartAt E x, chart_mem_atlas E x⟩
  mem_baseSet_at x := mem_chart_source E x
  coordChange := c2DirectionSphereCoordChange
  coordChange_self e x hx v := by
    apply Subtype.ext
    rw [c2DirectionSphereCoordChange_val e e hx hx]
    exact c2UnitChartTransport_self hx v.2
  continuousOn_coordChange := continuousOn_c2DirectionSphereCoordChange
  coordChange_comp e e' e'' x hx v := by
    apply Subtype.ext
    rw [c2DirectionSphereCoordChange_val e' e'' hx.1.2 hx.2,
      c2DirectionSphereCoordChange_val e e'' hx.1.1 hx.2,
      c2DirectionSphereCoordChange_val e e' hx.1.1 hx.1.2]
    exact c2UnitChartTransport_cocycle e.2 e'.2 e''.2 hx.1.1 hx.1.2 hx.2 v

abbrev C2DirectionSphereTotalSpace :=
  (c2DirectionSphereCore (E := E) (X := X)).TotalSpace

/-- Actual local trivializations supplied by the proved bundle core, rather than a provider. -/
noncomputable def c2DirectionSphereLocalTriv (e : atlas E X) :
    Trivialization (C2DirectionSphere E)
      (c2DirectionSphereCore (E := E) (X := X)).proj :=
  (c2DirectionSphereCore (E := E) (X := X)).localTriv e









end SingularityLab.Geometry


