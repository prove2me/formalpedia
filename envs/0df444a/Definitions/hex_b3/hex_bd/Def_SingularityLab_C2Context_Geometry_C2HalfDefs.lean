-- Prove2me | Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
-- name    : SingularityLab_C2Context_Geometry_C2HalfDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:10:35.303142+00:00
-- url     : https://prove2.me/theorems/b3bd2a6f-f6ad-54d8-bc6f-0099ac520de5
-- title:
--   A half-space chart carrier and its topological instances
-- statement:
--   This bundle retains the source's explicit half-space carrier, coordinate chart and coordinate map, together with the charted-space, separation, countability and smooth-atlas instances needed to use that carrier. The proved chart-domain and transition identities are included with those constructions.
--
--   These declarations are coordinate and topology support for the imported instance environment.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HalfDefs.lean, retained declarations within lines 32–114. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HalfDefs.lean#L32-L114. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace HalfSpace

open ContinuousLinearMap Filter Topology Set Manifold

abbrev E4 := StrictC2.E4

/-- The open half-space `U = {y | y₁ < 1}`. -/
def U : Set E4 := {y | y 1 < 1}

theorem isOpen_U : IsOpen U := isOpen_lt (continuous_apply 1) continuous_const

theorem mem_U {y : E4} : y ∈ U ↔ y 1 < 1 := Iff.rfl

/-- The carrier `X = {x : ℝ⁴ | x₁ < 1}` with the induced topology. -/
def HX : Type := U

instance : TopologicalSpace HX := inferInstanceAs (TopologicalSpace U)

instance : T2Space HX := inferInstanceAs (T2Space U)

instance : SecondCountableTopology HX := inferInstanceAs (SecondCountableTopology U)

/-- Coordinates of a point of `HX`. -/
def coord (x : HX) : E4 := Subtype.val (x : U)



/-- The point of `HX` with coordinates `y ∈ U`. -/
def mk (y : E4) (hy : y ∈ U) : HX := (⟨y, hy⟩ : U)







instance : Nonempty HX := ⟨mk 0 (by simp [mem_U])⟩

theorem isOpenEmbedding_coord : IsOpenEmbedding coord := isOpen_U.isOpenEmbedding_subtypeVal

/-- The single chart: the open embedding `coord : HX → E4`, source `univ`, target `U`. -/
noncomputable def chart : OpenPartialHomeomorph HX E4 :=
  IsOpenEmbedding.toOpenPartialHomeomorph coord isOpenEmbedding_coord



theorem chart_source : chart.source = univ := rfl





/-- The charted-space structure: atlas `{chart}`, `chartAt _ = chart`. -/
noncomputable instance : ChartedSpace E4 HX where
  atlas := {chart}
  chartAt _ := chart
  mem_chart_source x := by rw [chart_source]; exact mem_univ x
  chart_mem_atlas _ := mem_singleton _







theorem mem_atlas_iff {e : OpenPartialHomeomorph HX E4} : e ∈ atlas E4 HX ↔ e = chart :=
  Iff.rfl

theorem transition_eq_self {y : E4} (hy : y ∈ (chart.symm ≫ₕ chart).source) :
    (chart.symm ≫ₕ chart) y = y := by
  rw [OpenPartialHomeomorph.trans_source] at hy
  exact chart.right_inv hy.1

/-- The only transition is the identity of `U`: the atlas is smooth. -/
instance : HasGroupoid HX (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E4)) := by
  refine hasGroupoid_of_pregroupoid (contDiffPregroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E4)) ?_
  intro e e' he he'
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, range_id, inter_univ, preimage_id]
  rw [mem_atlas_iff.1 he, mem_atlas_iff.1 he']
  exact contDiffOn_id.congr fun y hy => transition_eq_self hy











end HalfSpace

end SingularityLab.Geometry


