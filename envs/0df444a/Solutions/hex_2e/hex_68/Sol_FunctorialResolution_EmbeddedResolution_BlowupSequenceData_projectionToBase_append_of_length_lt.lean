-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.BlowupSequenceData.projectionToBase_append_of_length_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:28:51.64383+00:00
-- url     : https://prove2.me/submissions/7d57f97f-0b63-46a1-b243-b751f90e7760

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Theorems.hex_d2.hex_a6.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_projectionToBase_append_of_le_length
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_61.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_lastIdeal
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
import Theorems.hex_90.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_projectionToBase_succ
import Theorems.hex_c8.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_projectionToBase_zero
import Theorems.hex_24.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_boundary
import Theorems.hex_65.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_center
import Theorems.hex_13.hex_97.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_ideal
import Theorems.hex_cf.hex_c4.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_length
import Theorems.hex_a4.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_7f.hex_4e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_schemeAt
import Theorems.hex_91.hex_62.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
import Theorems.hex_1c.hex_49.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toMarkedSequence_length
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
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


section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace BlowupSequenceData
variable {X : Scheme.{u}}
variable (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
private theorem blowupMorphism_eq_eqToHom_comp_of_eq {Y : Scheme.{u}} (d : BlowupSequenceData Y) {n n' : ℕ} (h : n = n')
    (e1 : d.obj (n + 1) = d.obj (n' + 1)) (e2 : d.obj n' = d.obj n) :
    d.map n = eqToHom e1 ≫ d.map n' ≫ eqToHom e2 := by
  subst h
  simp
private theorem append_schemeAt_of_eq_length_add_succ {Y : Scheme.{u}} (a : BlowupSequenceData Y)
    (b : BlowupSequenceData (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1) :
    (a.append b).obj i = b.obj (j + 1) := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [append_schemeAt_of_length_lt a b hgt, hsub]
private theorem append_blowupMorphism_of_eq_length_add_succ {Y : Scheme.{u}} (a : BlowupSequenceData Y)
    (b : BlowupSequenceData (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1)
    (e1 : (a.append b).obj (i + 1) = b.obj (j + 1 + 1))
    (e2 : b.obj (j + 1) = (a.append b).obj i) :
    (a.append b).map i = eqToHom e1 ≫ b.map (j + 1) ≫ eqToHom e2 := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [append_blowupMorphism_of_length_lt a b hgt, blowupMorphism_eq_eqToHom_comp_of_eq b hsub (by rw [hsub]) (by rw [hsub])]
  simp
private theorem projectionToBase_append_of_eq_length_add_succ {Y : Scheme.{u}} (a : BlowupSequenceData Y)
    (b : BlowupSequenceData (a.obj a.length)) :
    ∀ (j i : ℕ), i = a.length + j + 1 → ∀ (e : (a.append b).obj i = b.obj (j + 1)),
      projectionToBase (a.append b) i = eqToHom e ≫ projectionToBase b (j + 1) ≫ projectionToBase a a.length := by
  intro j
  induction j with
  | zero =>
      intro i hi e
      have hi' : i = a.length + 1 := by omega
      subst hi'
      rw [projectionToBase_succ (a.append b) a.length, append_blowupMorphism_length a b,
        projectionToBase_append_of_le_length a b le_rfl, projectionToBase_succ b 0, projectionToBase_zero b]
      simp
  | succ n ih =>
      intro i hi e
      have hi' : i = a.length + n + 1 + 1 := by omega
      subst hi'
      rw [projectionToBase_succ (a.append b) (a.length + n + 1),
        append_blowupMorphism_of_eq_length_add_succ a b (a.length + n + 1) n rfl
          (append_schemeAt_of_eq_length_add_succ a b (a.length + n + 1 + 1) (n + 1) (by omega))
          (append_schemeAt_of_eq_length_add_succ a b (a.length + n + 1) n rfl).symm,
        ih (a.length + n + 1) rfl (append_schemeAt_of_eq_length_add_succ a b (a.length + n + 1) n rfl),
        projectionToBase_succ b (n + 1)]
      simp
end BlowupSequenceData
namespace MarkedBlowupSequenceData
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
variable (s : MarkedBlowupSequenceData p I m E)
  (t : MarkedBlowupSequenceData (s.proj s.toBlowupSequenceData.length ≫ p) (s.ideal s.toBlowupSequenceData.length) m
    (s.boundary s.toBlowupSequenceData.length))
end MarkedBlowupSequenceData
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.BlowupSequenceData
variable {X : Scheme.{u}}
variable (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
namespace FunctorialResolution.EmbeddedResolution.BlowupSequenceData
theorem _root_.solution {i : ℕ} (h : s.length < i) :
    projectionToBase (s.append t) i =
      eqToHom (append_schemeAt_of_length_lt s t h) ≫ projectionToBase t (i - s.length) ≫ projectionToBase s s.length := by
  obtain ⟨j, rfl⟩ : ∃ j, i = s.length + j + 1 := ⟨i - s.length - 1, by omega⟩
  have hsub : s.length + j + 1 - s.length = j + 1 := by omega
  rw [projectionToBase_congr t hsub,
    projectionToBase_append_of_eq_length_add_succ s t j (s.length + j + 1) rfl
      (append_schemeAt_of_eq_length_add_succ s t (s.length + j + 1) j rfl)]
  simp
end FunctorialResolution.EmbeddedResolution.BlowupSequenceData
