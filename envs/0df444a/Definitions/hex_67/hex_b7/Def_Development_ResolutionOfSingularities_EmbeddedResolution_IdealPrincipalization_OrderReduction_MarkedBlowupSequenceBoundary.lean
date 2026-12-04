-- Prove2me | Definitions.hex_67.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MarkedBlowupSequenceBoundary
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MarkedBlowupSequenceBoundary
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:31:35.820499+00:00
-- url     : https://prove2.me/theorems/67b7ab87-f1d8-5ed3-aa4b-65d6385bd9cd
-- title:
--   Marked Blowup Sequence Boundary
-- statement:
--   Definitions and structural lemmas for Marked Blowup Sequence Boundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/MarkedBlowupSequenceBoundary.lean

import Mathlib
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Theorems.hex_97.hex_b1.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_restrict
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_3f.hex_92.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_boundary_length
import Theorems.hex_d1.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_controlledTransform_zero
import Theorems.hex_3d.hex_ce.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_blowupMorphism
import Theorems.hex_24.hex_76.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_boundary
import Theorems.hex_8e.hex_c0.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_center
import Theorems.hex_ce.hex_70.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_ideal
import Theorems.hex_42.hex_60.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_length
import Theorems.hex_f4.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_d9.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toBlowupSequenceData
import Theorems.hex_6b.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toSequenceOfBlowups
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_18.hex_06.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_length
import Theorems.hex_22.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_schemeAt_succ
import Theorems.hex_61.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_lastIdeal
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
import Theorems.hex_24.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_boundary
import Theorems.hex_65.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_center
import Theorems.hex_13.hex_97.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_ideal
import Theorems.hex_cf.hex_c4.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_length
import Theorems.hex_a4.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_7f.hex_4e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_schemeAt
import Theorems.hex_91.hex_62.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
import Theorems.hex_1c.hex_49.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toMarkedSequence_length
import Theorems.hex_ab.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_exceptionalIdeal_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.controlledTransform_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_schemeAt_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_lastIdeal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.exceptionalIdeal_id


set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
section
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
@[simp]
theorem EtaleChart.map_restrict {U : X.Opens} {n : ℕ} (c : EtaleChart p U n)
    {V : X.Opens} (hVU : V ≤ U) :
    (c.restrict hVU).map = X.homOfLE hVU ≫ c.map :=
  c.restrict_map hVU
theorem getElemOpt_append_length_add.{v} {α : Type v} (L₂ : List α) :
    ∀ (L₁ : List α) (i : ℕ), (L₁ ++ L₂)[L₁.length + i]? = L₂[i]? := by
  intro L₁
  induction L₁ with
  | nil => intro i; simp
  | cons b L ih =>
      intro i
      have hlen : (b :: L).length + i = (L.length + i) + 1 := by
        simp only [List.length_cons]; omega
      rw [List.cons_append, hlen, List.getElem?_cons_succ]
      exact ih i
theorem getElem_append_length_add.{v} {α : Type v} (L₁ L₂ : List α) (i : ℕ)
    (hi : i < L₂.length) (hi' : L₁.length + i < (L₁ ++ L₂).length) :
    (L₁ ++ L₂)[L₁.length + i]'hi' = L₂[i]'hi := by
  have h1 := getElemOpt_append_length_add L₂ L₁ i
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h1
  exact Option.some.inj h1
end
namespace MarkedBlowupSequenceData
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
theorem boundary_length (u : MarkedBlowupSequenceData p I m E) (t : ℕ) (ht : t ≤ u.length) :
    (u.boundary t).length = E.length + t := by
  revert ht
  induction t with
  | zero =>
      intro _
      simp [u.boundary_zero]
  | succ j ih =>
      intro ht
      have hj : j < u.length := ht
      rw [u.boundary_succ j hj, List.length_append, List.length_map, ih (le_of_lt hj)]
      simp only [List.length_cons, List.length_nil]
      omega
theorem index_lt_boundary_length (u : MarkedBlowupSequenceData p I m E) {t : ℕ} (ht : t ≤ u.length)
    {i : ℕ} (hi : i < E.length) : i < (u.boundary t).length := by
  rw [u.boundary_length t ht]
  omega
theorem getElemOpt_map_append.{v, w} {α : Type v} {β : Type w} (f : α → β) (T : List β) :
    ∀ (L : List α) (i : ℕ), i < L.length → (List.map f L ++ T)[i]? = Option.map f (L[i]?) := by
  intro L
  induction L with
  | nil =>
      intro i hi
      simp at hi
  | cons a L ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
          have hj : j < L.length := by
            simp only [List.length_cons] at hi
            omega
          simp only [List.map_cons, List.cons_append, List.getElem?_cons_succ]
          exact ih j hj
theorem getElem_map_append.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (L : List α) (T : List β) (i : ℕ) (hi : i < L.length)
    (hi' : i < (List.map f L ++ T).length) :
    (List.map f L ++ T)[i]'hi' = f (L[i]'hi) := by
  have h := getElemOpt_map_append f T L i hi
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h
  simpa using h
end MarkedBlowupSequenceData
end FunctorialResolution.EmbeddedResolution
end


