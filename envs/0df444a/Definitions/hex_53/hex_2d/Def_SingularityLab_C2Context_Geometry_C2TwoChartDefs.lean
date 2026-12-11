-- Prove2me | Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
-- name    : SingularityLab_C2Context_Geometry_C2TwoChartDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:12:11.405283+00:00
-- url     : https://prove2.me/theorems/532d36dc-623a-5059-9132-a366ccdd9bff
-- title:
--   An explicit two-chart carrier and compatible chart instances
-- statement:
--   The source's explicit carrier is equipped with its two coordinate charts and the specified coordinate transformations $P$ and $P^{-1}$. The retained proofs verify inverse identities, transition expressions, smoothness and the required topological and charted-space instances.
--
--   This bundle supplies the actual coordinate construction and the instances that its consumers import.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2TwoChartDefs.lean, retained declarations within lines 36–197. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2TwoChartDefs.lean#L36-L197. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

abbrev E4 := StrictC2.E4



/-- A fresh carrier type with a single coordinate field. -/
structure Carrier where
  coord : E4

instance : TopologicalSpace Carrier := TopologicalSpace.induced Carrier.coord inferInstance

/-- The actual homeomorphism `Carrier ≃ₜ E4` (`coord` and its inverse `mk`). -/
def H : Carrier ≃ₜ E4 where
  toFun := Carrier.coord
  invFun := Carrier.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id





instance : T2Space Carrier := H.isEmbedding.t2Space

instance : SecondCountableTopology Carrier := H.secondCountableTopology



/-- `P(t,x,y,z) = (t, x + t², y, z)`. -/
noncomputable def P (y : E4) : E4 := y + (y 0 ^ 2) • StrictC2.ev 1

/-- `Pinv(t,x,y,z) = (t, x - t², y, z)`. -/
noncomputable def Pinv (y : E4) : E4 := y - (y 0 ^ 2) • StrictC2.ev 1

theorem P_zero (y : E4) : (P y) 0 = y 0 := by simp [P, StrictC2.ev]

theorem Pinv_zero (y : E4) : (Pinv y) 0 = y 0 := by simp [Pinv, StrictC2.ev]

theorem P_Pinv (y : E4) : P (Pinv y) = y := by
  rw [P, Pinv_zero]; simp [Pinv]

theorem Pinv_P (y : E4) : Pinv (P y) = y := by
  rw [Pinv, P_zero]; simp [P]

theorem contDiff_P {n : WithTop ℕ∞} : ContDiff ℝ n P :=
  contDiff_id.add (((contDiff_apply ℝ ℝ (0 : Fin 4)).pow 2).smul contDiff_const)

theorem contDiff_Pinv {n : WithTop ℕ∞} : ContDiff ℝ n Pinv :=
  contDiff_id.sub (((contDiff_apply ℝ ℝ (0 : Fin 4)).pow 2).smul contDiff_const)



/-- `eMinus = H` restricted to `{t < 1}`. -/
noncomputable def eMinus : OpenPartialHomeomorph Carrier E4 where
  toFun := H
  invFun := H.symm
  source := {p | (H p) 0 < 1}
  target := {y | y 0 < 1}
  map_source' := fun _ hp => hp
  map_target' := fun _ hy => hy
  left_inv' := fun p _ => H.symm_apply_apply p
  right_inv' := fun y _ => H.apply_symm_apply y
  open_source := isOpen_lt ((continuous_apply 0).comp H.continuous) continuous_const
  open_target := isOpen_lt (continuous_apply 0) continuous_const
  continuousOn_toFun := H.continuous.continuousOn
  continuousOn_invFun := H.symm.continuous.continuousOn

/-- `ePlus = P ∘ H` restricted to `{t > -1}`. -/
noncomputable def ePlus : OpenPartialHomeomorph Carrier E4 where
  toFun := fun p => P (H p)
  invFun := fun y => H.symm (Pinv y)
  source := {p | -1 < (H p) 0}
  target := {y | -1 < y 0}
  map_source' := fun p hp => by
    show -1 < (P (H p)) 0
    rw [P_zero]; exact hp
  map_target' := fun y hy => by
    show -1 < (H (H.symm (Pinv y))) 0
    rw [H.apply_symm_apply, Pinv_zero]; exact hy
  left_inv' := fun p _ => by
    show H.symm (Pinv (P (H p))) = p
    rw [Pinv_P, H.symm_apply_apply]
  right_inv' := fun y _ => by
    show P (H (H.symm (Pinv y))) = y
    rw [H.apply_symm_apply, P_Pinv]
  open_source := isOpen_lt continuous_const ((continuous_apply 0).comp H.continuous)
  open_target := isOpen_lt continuous_const (continuous_apply 0)
  continuousOn_toFun := ((contDiff_P (n := 0)).continuous.comp H.continuous).continuousOn
  continuousOn_invFun := (H.symm.continuous.comp (contDiff_Pinv (n := 0)).continuous).continuousOn



















/-- The charted-space structure: atlas `{eMinus, ePlus}`, `chartAt p = eMinus` iff `t(p) < 0`. -/
noncomputable instance : ChartedSpace E4 Carrier where
  atlas := {eMinus, ePlus}
  chartAt p := if (H p) 0 < 0 then eMinus else ePlus
  mem_chart_source p := by
    by_cases h : (H p) 0 < 0
    · rw [if_pos h]; show (H p) 0 < 1; linarith
    · rw [if_neg h]; show -1 < (H p) 0; linarith [not_lt.1 h]
  chart_mem_atlas p := by
    by_cases h : (H p) 0 < 0
    · rw [if_pos h]; exact mem_insert _ _
    · rw [if_neg h]; exact mem_insert_of_mem _ rfl









theorem mem_atlas_iff {e : OpenPartialHomeomorph Carrier E4} :
    e ∈ atlas E4 Carrier ↔ e = eMinus ∨ e = ePlus := Iff.rfl

theorem coe_trans_mm : ⇑(eMinus.symm.trans eMinus) = id := by
  funext y; simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, id]
  exact H.apply_symm_apply y

theorem coe_trans_mp : ⇑(eMinus.symm.trans ePlus) = P := by
  funext y; simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  show P (H (H.symm y)) = P y
  rw [H.apply_symm_apply]

theorem coe_trans_pm : ⇑(ePlus.symm.trans eMinus) = Pinv := by
  funext y; simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  exact H.apply_symm_apply (Pinv y)

theorem coe_trans_pp : ⇑(ePlus.symm.trans ePlus) = id := by
  funext y; simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, id]
  show P (H (H.symm (Pinv y))) = y
  rw [H.apply_symm_apply, P_Pinv]

/-- The four transitions are `id`, `P`, `Pinv`, `id`: the atlas is smooth. -/
instance : HasGroupoid Carrier (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E4)) := by
  refine hasGroupoid_of_pregroupoid (contDiffPregroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E4)) ?_
  intro e e' he he'
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, range_id, inter_univ, preimage_id]
  rcases mem_atlas_iff.1 he with rfl | rfl <;> rcases mem_atlas_iff.1 he' with rfl | rfl
  · rw [coe_trans_mm]; exact contDiff_id.contDiffOn
  · rw [coe_trans_mp]; exact contDiff_P.contDiffOn
  · rw [coe_trans_pm]; exact contDiff_Pinv.contDiffOn
  · rw [coe_trans_pp]; exact contDiff_id.contDiffOn



































































end TwoChart

end SingularityLab.Geometry


