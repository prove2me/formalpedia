-- Prove2me | Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:47:31.983127+00:00
-- url     : https://prove2.me/theorems/c078c11f-1863-5e95-95b8-aa16091ccaeb
-- title:
--   Append
-- statement:
--   Definitions and structural lemmas for Append, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedBlowupSequence/Append.lean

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
import Theorems.hex_f8.hex_92.Thm_FunctorialResolution_Blowup_exceptionalIdeal_eq_comap
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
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


set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.FunctorialResolution.Blowup.IsBlowupAlongIdealSheaf.of_eq {A A' B B' : Scheme.{u}} {π : A ⟶ B} {J : B.IdealSheafData}
    (h : FunctorialResolution.Blowup.IsBlowupAlongIdealSheaf π J) (hA : A = A') (hB : B = B') :
    FunctorialResolution.Blowup.IsBlowupAlongIdealSheaf (eqToHom hA.symm ≫ π ≫ eqToHom hB) (J.comap (eqToHom hB.symm)) := by
  subst hA
  subst hB
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h
namespace BlowupSequenceData
variable {X : Scheme.{u}}
theorem projectionToBase_congr (d : BlowupSequenceData X) {n n' : ℕ} (h : n = n') :
    projectionToBase d n = eqToHom (congrArg d.obj h) ≫ projectionToBase d n' := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
variable (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
def appendSchemeAt (i : ℕ) : Scheme.{u} :=
  if i ≤ s.length then s.obj i else t.obj (i - s.length)
theorem appendSchemeAt_of_le_length {i : ℕ} (h : i ≤ s.length) : appendSchemeAt s t i = s.obj i := if_pos h
theorem appendSchemeAt_of_length_lt {i : ℕ} (h : s.length < i) :
    appendSchemeAt s t i = t.obj (i - s.length) := if_neg (not_le.2 h)
theorem appendSchemeAt_zero : appendSchemeAt s t 0 = s.obj 0 := appendSchemeAt_of_le_length s t (Nat.zero_le _)
theorem appendSchemeAt_succ_of_lt_length {i : ℕ} (h : i < s.length) :
    appendSchemeAt s t (i + 1) = s.obj (i + 1) :=
  appendSchemeAt_of_le_length s t (by omega)
theorem appendSchemeAt_of_eq_length {i : ℕ} (h : i = s.length) : appendSchemeAt s t i = s.obj s.length := by
  subst h
  exact appendSchemeAt_of_le_length s t le_rfl
theorem appendSchemeAt_succ_of_eq_length {i : ℕ} (h : i = s.length) :
    appendSchemeAt s t (i + 1) = t.obj 1 := by
  subst h
  have h2 : s.length + 1 - s.length = 1 := by omega
  rw [appendSchemeAt_of_length_lt s t (by omega), h2]
theorem appendSchemeAt_succ_of_length_lt {i : ℕ} (h : s.length < i) :
    appendSchemeAt s t (i + 1) = t.obj (i - s.length + 1) := by
  have h2 : i + 1 - s.length = i - s.length + 1 := by omega
  rw [appendSchemeAt_of_length_lt s t (by omega), h2]
def appendBlowupMorphism (i : ℕ) : appendSchemeAt s t (i + 1) ⟶ appendSchemeAt s t i :=
  if h : i < s.length then
    eqToHom (appendSchemeAt_succ_of_lt_length s t h) ≫ s.map i ≫ eqToHom (appendSchemeAt_of_le_length s t (le_of_lt h)).symm
  else if h2 : s.length < i then
    eqToHom (appendSchemeAt_succ_of_length_lt s t h2) ≫ t.map (i - s.length) ≫
      eqToHom (appendSchemeAt_of_length_lt s t h2).symm
  else
    eqToHom (appendSchemeAt_succ_of_eq_length s t (by omega)) ≫ t.map 0 ≫ t.isoZero.hom ≫
      eqToHom (appendSchemeAt_of_eq_length s t (by omega)).symm
def appendCenter (i : ℕ) : (appendSchemeAt s t i).IdealSheafData :=
  if h : i < s.length then (s.center i).comap (eqToHom (appendSchemeAt_of_le_length s t (le_of_lt h)))
  else if h2 : s.length < i then (t.center (i - s.length)).comap (eqToHom (appendSchemeAt_of_length_lt s t h2))
  else ((t.center 0).comap t.isoZero.inv).comap (eqToHom (appendSchemeAt_of_eq_length s t (by omega)))
theorem isBlowupAlongIdealSheaf_appendBlowupMorphism (i : ℕ) (hi : i < s.length + t.length) :
    Blowup.IsBlowupAlongIdealSheaf (appendBlowupMorphism s t i) (appendCenter s t i) := by
  rcases lt_trichotomy i s.length with h | h | h
  · have hmap : appendBlowupMorphism s t i =
        eqToHom (appendSchemeAt_succ_of_lt_length s t h) ≫ s.map i ≫
          eqToHom (appendSchemeAt_of_le_length s t (le_of_lt h)).symm := dif_pos h
    have hcen : appendCenter s t i =
        (s.center i).comap (eqToHom (appendSchemeAt_of_le_length s t (le_of_lt h))) := dif_pos h
    rw [hmap, hcen]
    exact Blowup.IsBlowupAlongIdealSheaf.of_eq (s.isBlowup i h) (appendSchemeAt_succ_of_lt_length s t h).symm
      (appendSchemeAt_of_le_length s t (le_of_lt h)).symm
  · subst h
    have ht : 0 < t.length := by omega
    have hmap : appendBlowupMorphism s t s.length =
        eqToHom (appendSchemeAt_succ_of_eq_length s t (rfl : s.length = s.length)) ≫ t.map 0 ≫
          t.isoZero.hom ≫
            eqToHom (appendSchemeAt_of_eq_length s t (rfl : s.length = s.length)).symm :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    have hcen : appendCenter s t s.length =
        ((t.center 0).comap t.isoZero.inv).comap
          (eqToHom (appendSchemeAt_of_eq_length s t (rfl : s.length = s.length))) :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    rw [hmap, hcen, ← Category.assoc (t.map 0) t.isoZero.hom]
    exact Blowup.IsBlowupAlongIdealSheaf.of_eq (Blowup.IsBlowupAlongIdealSheaf.comp_iso_hom (t.isBlowup 0 ht) t.isoZero)
      (appendSchemeAt_succ_of_eq_length s t (rfl : s.length = s.length)).symm
      (appendSchemeAt_of_eq_length s t (rfl : s.length = s.length)).symm
  · have hlt : i - s.length < t.length := by omega
    have hmap : appendBlowupMorphism s t i =
        eqToHom (appendSchemeAt_succ_of_length_lt s t h) ≫ t.map (i - s.length) ≫
          eqToHom (appendSchemeAt_of_length_lt s t h).symm :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    have hcen : appendCenter s t i =
        (t.center (i - s.length)).comap (eqToHom (appendSchemeAt_of_length_lt s t h)) :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    rw [hmap, hcen]
    exact Blowup.IsBlowupAlongIdealSheaf.of_eq (t.isBlowup (i - s.length) hlt)
      (appendSchemeAt_succ_of_length_lt s t h).symm (appendSchemeAt_of_length_lt s t h).symm
def append : BlowupSequenceData X where
  length := s.length + t.length
  obj := appendSchemeAt s t
  map := appendBlowupMorphism s t
  isoZero := eqToIso (appendSchemeAt_zero s t) ≪≫ s.isoZero
  center := appendCenter s t
  isBlowup := fun i hi => isBlowupAlongIdealSheaf_appendBlowupMorphism s t i hi
@[simp]
theorem append_length : (s.append t).length = s.length + t.length := rfl
theorem append_schemeAt_of_le_length {i : ℕ} (h : i ≤ s.length) : (s.append t).obj i = s.obj i :=
  appendSchemeAt_of_le_length s t h
theorem append_schemeAt_of_length_lt {i : ℕ} (h : s.length < i) :
    (s.append t).obj i = t.obj (i - s.length) :=
  appendSchemeAt_of_length_lt s t h
theorem append_schemeAt_zero : (s.append t).obj 0 = s.obj 0 := appendSchemeAt_zero s t
theorem append_schemeAt_succ_of_lt_length {i : ℕ} (h : i < s.length) :
    (s.append t).obj (i + 1) = s.obj (i + 1) :=
  appendSchemeAt_succ_of_lt_length s t h
theorem append_schemeAt_succ_of_length_lt {i : ℕ} (h : s.length < i) :
    (s.append t).obj (i + 1) = t.obj (i - s.length + 1) :=
  appendSchemeAt_succ_of_length_lt s t h
theorem append_schemeAt_length_succ : (s.append t).obj (s.length + 1) = t.obj 1 :=
  appendSchemeAt_succ_of_eq_length s t rfl
theorem append_schemeAt_length_add_length (h : 0 < t.length) :
    (s.append t).obj (s.length + t.length) = t.obj t.length := by
  have h2 : s.length + t.length - s.length = t.length := by omega
  show appendSchemeAt s t (s.length + t.length) = t.obj t.length
  rw [appendSchemeAt_of_length_lt s t (by omega), h2]
theorem append_blowupMorphism_of_lt_length {i : ℕ} (h : i < s.length) :
    (s.append t).map i =
      eqToHom (append_schemeAt_succ_of_lt_length s t h) ≫ s.map i ≫
        eqToHom (append_schemeAt_of_le_length s t (le_of_lt h)).symm := by
  exact dif_pos h
theorem append_blowupMorphism_of_length_lt {i : ℕ} (h : s.length < i) :
    (s.append t).map i =
      eqToHom (append_schemeAt_succ_of_length_lt s t h) ≫ t.map (i - s.length) ≫
        eqToHom (append_schemeAt_of_length_lt s t h).symm := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
theorem append_blowupMorphism_length :
    (s.append t).map s.length =
      eqToHom (append_schemeAt_length_succ s t) ≫ t.map 0 ≫ t.isoZero.hom ≫
        eqToHom (append_schemeAt_of_le_length s t (le_refl s.length)).symm := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
theorem append_center_of_lt_length {i : ℕ} (h : i < s.length) :
    (s.append t).center i = (s.center i).comap (eqToHom (append_schemeAt_of_le_length s t (le_of_lt h))) := by
  exact dif_pos h
theorem append_center_of_length_lt {i : ℕ} (h : s.length < i) :
    (s.append t).center i =
      (t.center (i - s.length)).comap (eqToHom (append_schemeAt_of_length_lt s t h)) := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
theorem append_center_length :
    (s.append t).center s.length =
      ((t.center 0).comap t.isoZero.inv).comap
        (eqToHom (append_schemeAt_of_le_length s t (le_refl s.length))) := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
end BlowupSequenceData
structure ComapIsoInvariance : Prop where
  coSupport_comap : ∀ {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ),
    orderAtLeastLocus (J.comap e.hom) n = ⇑e.hom.base ⁻¹' orderAtLeastLocus J n
  hasSNCWith_comap : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (F : List Y.IdealSheafData), HasStrictNormalCrossingsWith q Z F →
      HasStrictNormalCrossingsWith (e.hom ≫ q) (Z.comap e.hom) (F.map (fun D => D.comap e.hom))
  smooth_comap : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ q) →
      AlgebraicGeometry.Smooth ((Z.comap e.hom).subschemeι ≫ e.hom ≫ q)
  strictTransform_comap : ∀ {X X₁ Y : Scheme.{u}} (π : X₁ ⟶ X) (e : X ≅ Y)
    (Z D : Y.IdealSheafData),
    Blowup.strictTransform (π ≫ e.hom) Z D = Blowup.strictTransform π (Z.comap e.hom) (D.comap e.hom)
namespace MarkedBlowupSequenceData
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
variable (s : MarkedBlowupSequenceData p I m E)
  (t : MarkedBlowupSequenceData (s.proj s.toBlowupSequenceData.length ≫ p) (s.ideal s.toBlowupSequenceData.length) m
    (s.boundary s.toBlowupSequenceData.length))
def appendToBlowupSequenceData : BlowupSequenceData X := s.toBlowupSequenceData.append t.toBlowupSequenceData
@[simp]
theorem appendToBlowupSequenceData_length :
    (s.appendToBlowupSequenceData t).length = s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := rfl
theorem appendToBlowupSequenceData_schemeAt_of_le_length {i : ℕ} (h : i ≤ s.toBlowupSequenceData.length) :
    (s.appendToBlowupSequenceData t).obj i = s.toBlowupSequenceData.obj i :=
  BlowupSequenceData.append_schemeAt_of_le_length s.toBlowupSequenceData t.toBlowupSequenceData h
theorem appendToBlowupSequenceData_schemeAt_of_length_lt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    (s.appendToBlowupSequenceData t).obj i = t.toBlowupSequenceData.obj (i - s.toBlowupSequenceData.length) :=
  BlowupSequenceData.append_schemeAt_of_length_lt s.toBlowupSequenceData t.toBlowupSequenceData h
theorem appendToBlowupSequenceData_schemeAt_zero : (s.appendToBlowupSequenceData t).obj 0 = s.toBlowupSequenceData.obj 0 :=
  BlowupSequenceData.append_schemeAt_zero s.toBlowupSequenceData t.toBlowupSequenceData
theorem appendToBlowupSequenceData_schemeAt_succ_of_lt_length {i : ℕ} (h : i < s.toBlowupSequenceData.length) :
    (s.appendToBlowupSequenceData t).obj (i + 1) = s.toBlowupSequenceData.obj (i + 1) :=
  BlowupSequenceData.append_schemeAt_succ_of_lt_length s.toBlowupSequenceData t.toBlowupSequenceData h
theorem appendToBlowupSequenceData_schemeAt_succ_of_length_lt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    (s.appendToBlowupSequenceData t).obj (i + 1) =
      t.toBlowupSequenceData.obj (i - s.toBlowupSequenceData.length + 1) :=
  BlowupSequenceData.append_schemeAt_succ_of_length_lt s.toBlowupSequenceData t.toBlowupSequenceData h
theorem appendToBlowupSequenceData_schemeAt_length_succ :
    (s.appendToBlowupSequenceData t).obj (s.toBlowupSequenceData.length + 1) = t.toBlowupSequenceData.obj 1 :=
  BlowupSequenceData.append_schemeAt_length_succ s.toBlowupSequenceData t.toBlowupSequenceData
theorem appendToBlowupSequenceData_schemeAt_length_add_length (h : 0 < t.toBlowupSequenceData.length) :
    (s.appendToBlowupSequenceData t).obj (s.toBlowupSequenceData.length + t.toBlowupSequenceData.length) =
      t.toBlowupSequenceData.obj t.toBlowupSequenceData.length :=
  BlowupSequenceData.append_schemeAt_length_add_length s.toBlowupSequenceData t.toBlowupSequenceData h
theorem appendToBlowupSequenceData_isoObjZero_hom :
    (s.appendToBlowupSequenceData t).isoZero.hom =
      eqToHom (appendToBlowupSequenceData_schemeAt_zero s t) ≫ s.toBlowupSequenceData.isoZero.hom := rfl
theorem appendToBlowupSequenceData_blowupMorphism_of_lt_length {i : ℕ} (h : i < s.toBlowupSequenceData.length) :
    (s.appendToBlowupSequenceData t).map i =
      eqToHom (appendToBlowupSequenceData_schemeAt_succ_of_lt_length s t h) ≫ s.toBlowupSequenceData.map i ≫
        eqToHom (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_of_lt h)).symm :=
  BlowupSequenceData.append_blowupMorphism_of_lt_length s.toBlowupSequenceData t.toBlowupSequenceData h
theorem appendToBlowupSequenceData_blowupMorphism_of_length_lt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    (s.appendToBlowupSequenceData t).map i =
      eqToHom (appendToBlowupSequenceData_schemeAt_succ_of_length_lt s t h) ≫
        t.toBlowupSequenceData.map (i - s.toBlowupSequenceData.length) ≫
        eqToHom (appendToBlowupSequenceData_schemeAt_of_length_lt s t h).symm :=
  BlowupSequenceData.append_blowupMorphism_of_length_lt s.toBlowupSequenceData t.toBlowupSequenceData h
theorem appendToBlowupSequenceData_blowupMorphism_length :
    (s.appendToBlowupSequenceData t).map s.toBlowupSequenceData.length =
      eqToHom (appendToBlowupSequenceData_schemeAt_length_succ s t) ≫ t.toBlowupSequenceData.map 0 ≫
        t.toBlowupSequenceData.isoZero.hom ≫
        eqToHom (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_refl s.toBlowupSequenceData.length)).symm :=
  BlowupSequenceData.append_blowupMorphism_length s.toBlowupSequenceData t.toBlowupSequenceData
theorem appendToBlowupSequenceData_center_of_lt_length {i : ℕ} (h : i < s.toBlowupSequenceData.length) :
    (s.appendToBlowupSequenceData t).center i =
      (s.toBlowupSequenceData.center i).comap (eqToHom (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_of_lt h))) :=
  BlowupSequenceData.append_center_of_lt_length s.toBlowupSequenceData t.toBlowupSequenceData h
theorem appendToBlowupSequenceData_center_of_length_lt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    (s.appendToBlowupSequenceData t).center i =
      (t.toBlowupSequenceData.center (i - s.toBlowupSequenceData.length)).comap
        (eqToHom (appendToBlowupSequenceData_schemeAt_of_length_lt s t h)) :=
  BlowupSequenceData.append_center_of_length_lt s.toBlowupSequenceData t.toBlowupSequenceData h
theorem appendToBlowupSequenceData_center_length :
    (s.appendToBlowupSequenceData t).center s.toBlowupSequenceData.length =
      ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv).comap
        (eqToHom (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_refl s.toBlowupSequenceData.length))) :=
  BlowupSequenceData.append_center_length s.toBlowupSequenceData t.toBlowupSequenceData
def appendProjectionToBase (i : ℕ) : (s.appendToBlowupSequenceData t).obj i ⟶ X :=
  if h : i ≤ s.toBlowupSequenceData.length then
    eqToHom (appendToBlowupSequenceData_schemeAt_of_le_length s t h) ≫ s.proj i
  else
    eqToHom (appendToBlowupSequenceData_schemeAt_of_length_lt s t (not_le.1 h)) ≫ t.proj (i - s.toBlowupSequenceData.length) ≫
      s.proj s.toBlowupSequenceData.length
theorem appendProjectionToBase_of_le_length {i : ℕ} (h : i ≤ s.toBlowupSequenceData.length) :
    s.appendProjectionToBase t i = eqToHom (appendToBlowupSequenceData_schemeAt_of_le_length s t h) ≫ s.proj i :=
  dif_pos h
theorem appendProjectionToBase_of_length_lt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    s.appendProjectionToBase t i =
      eqToHom (appendToBlowupSequenceData_schemeAt_of_length_lt s t h) ≫ t.proj (i - s.toBlowupSequenceData.length) ≫
        s.proj s.toBlowupSequenceData.length :=
  dif_neg (not_le.2 h)
def appendIdeal (i : ℕ) : ((s.appendToBlowupSequenceData t).obj i).IdealSheafData :=
  if h : i ≤ s.toBlowupSequenceData.length then
    (s.ideal i).comap (eqToHom (appendToBlowupSequenceData_schemeAt_of_le_length s t h))
  else
    (t.ideal (i - s.toBlowupSequenceData.length)).comap (eqToHom (appendToBlowupSequenceData_schemeAt_of_length_lt s t (not_le.1 h)))
theorem appendIdeal_of_le_length {i : ℕ} (h : i ≤ s.toBlowupSequenceData.length) :
    s.appendIdeal t i = (s.ideal i).comap (eqToHom (appendToBlowupSequenceData_schemeAt_of_le_length s t h)) :=
  dif_pos h
theorem appendIdeal_of_length_lt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    s.appendIdeal t i =
      (t.ideal (i - s.toBlowupSequenceData.length)).comap (eqToHom (appendToBlowupSequenceData_schemeAt_of_length_lt s t h)) :=
  dif_neg (not_le.2 h)
theorem comap_eqToHom_congr {A : Scheme.{u}} (F : ℕ → Scheme.{u})
    (G : ∀ n : ℕ, (F n).IdealSheafData) {i j : ℕ} (hij : i = j)
    (hi : A = F i) (hj : A = F j) :
    (G i).comap (eqToHom hi) = (G j).comap (eqToHom hj) := by
  subst hij
  rfl
theorem appendIdeal_length_succ :
    s.appendIdeal t (s.toBlowupSequenceData.length + 1) =
      (t.ideal 1).comap (eqToHom (appendToBlowupSequenceData_schemeAt_length_succ s t)) := by
  have hlt : s.toBlowupSequenceData.length < s.toBlowupSequenceData.length + 1 := Nat.lt_succ_self _
  refine (appendIdeal_of_length_lt s t hlt).trans ?_
  exact comap_eqToHom_congr (fun n => t.toBlowupSequenceData.obj n)
    (fun n => t.ideal n) (by omega) (appendToBlowupSequenceData_schemeAt_of_length_lt s t hlt)
    (appendToBlowupSequenceData_schemeAt_length_succ s t)
def appendBoundary (i : ℕ) : List ((s.appendToBlowupSequenceData t).obj i).IdealSheafData :=
  if h : i ≤ s.toBlowupSequenceData.length then
    (s.boundary i).map (fun D => D.comap (eqToHom (appendToBlowupSequenceData_schemeAt_of_le_length s t h)))
  else
    (t.boundary (i - s.toBlowupSequenceData.length)).map
      (fun D => D.comap (eqToHom (appendToBlowupSequenceData_schemeAt_of_length_lt s t (not_le.1 h))))
theorem appendBoundary_of_le_length {i : ℕ} (h : i ≤ s.toBlowupSequenceData.length) :
    s.appendBoundary t i =
      (s.boundary i).map (fun D => D.comap (eqToHom (appendToBlowupSequenceData_schemeAt_of_le_length s t h))) :=
  dif_pos h
theorem appendBoundary_of_length_lt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    s.appendBoundary t i =
      (t.boundary (i - s.toBlowupSequenceData.length)).map
        (fun D => D.comap (eqToHom (appendToBlowupSequenceData_schemeAt_of_length_lt s t h))) :=
  dif_neg (not_le.2 h)
theorem map_comap_eqToHom_congr {A : Scheme.{u}}
    {F : ℕ → Scheme.{u}} (B : ∀ n : ℕ, List (F n).IdealSheafData) (i j : ℕ) (hij : i = j)
    (e : A = F i) (e' : A = F j) :
    (B i).map (fun D => D.comap (eqToHom e)) = (B j).map (fun D => D.comap (eqToHom e')) := by
  subst hij
  rfl
theorem appendBoundary_length_succ :
    s.appendBoundary t (s.toBlowupSequenceData.length + 1) =
      (t.boundary 1).map (fun D => D.comap (eqToHom (appendToBlowupSequenceData_schemeAt_length_succ s t))) := by
  have hlt : s.toBlowupSequenceData.length < s.toBlowupSequenceData.length + 1 := Nat.lt_succ_self _
  refine (appendBoundary_of_length_lt s t hlt).trans ?_
  exact map_comap_eqToHom_congr
    (A := (s.appendToBlowupSequenceData t).obj (s.toBlowupSequenceData.length + 1))
    (F := fun n => t.toBlowupSequenceData.obj n) (fun n => t.boundary n)
    (s.toBlowupSequenceData.length + 1 - s.toBlowupSequenceData.length) 1 (by omega)
    (appendToBlowupSequenceData_schemeAt_of_length_lt s t hlt) (appendToBlowupSequenceData_schemeAt_length_succ s t)
theorem appendProjectionToBase_zero : s.appendProjectionToBase t 0 = (s.appendToBlowupSequenceData t).isoZero.hom := by
  rw [appendProjectionToBase_of_le_length s t (Nat.zero_le _), appendToBlowupSequenceData_isoObjZero_hom, s.proj_zero]
theorem projectionToBase_congr (d : MarkedBlowupSequenceData p I m E) {i j : ℕ} (h : i = j) :
    d.proj i = eqToHom (congrArg d.toBlowupSequenceData.obj h) ≫ d.proj j := by
  subst h
  simp
theorem appendProjectionToBase_succ (i : ℕ) :
    s.appendProjectionToBase t (i + 1) = (s.appendToBlowupSequenceData t).map i ≫ s.appendProjectionToBase t i := by
  rcases lt_trichotomy i s.toBlowupSequenceData.length with h | h | h
  · have h1 : i + 1 ≤ s.toBlowupSequenceData.length := by omega
    rw [appendProjectionToBase_of_le_length s t h1, appendToBlowupSequenceData_blowupMorphism_of_lt_length s t h, appendProjectionToBase_of_le_length s t (le_of_lt h),
      s.proj_succ i]
    simp
  · subst h
    have hlt : s.toBlowupSequenceData.length < s.toBlowupSequenceData.length + 1 := by omega
    have hsub : s.toBlowupSequenceData.length + 1 - s.toBlowupSequenceData.length = 1 := by omega
    have hp1 : t.proj 1 = t.toBlowupSequenceData.map 0 ≫ t.proj 0 := t.proj_succ 0
    rw [appendProjectionToBase_of_length_lt s t hlt, appendToBlowupSequenceData_blowupMorphism_length s t,
      appendProjectionToBase_of_le_length s t (le_refl s.toBlowupSequenceData.length),
      projectionToBase_congr t hsub, hp1, t.proj_zero]
    simp
  · have h1 : s.toBlowupSequenceData.length < i + 1 := by omega
    have hsub : i + 1 - s.toBlowupSequenceData.length = (i - s.toBlowupSequenceData.length) + 1 := by omega
    have hp1 : t.proj (i - s.toBlowupSequenceData.length + 1) =
        t.toBlowupSequenceData.map (i - s.toBlowupSequenceData.length) ≫ t.proj (i - s.toBlowupSequenceData.length) :=
      t.proj_succ _
    rw [appendProjectionToBase_of_length_lt s t h1, appendToBlowupSequenceData_blowupMorphism_of_length_lt s t h, appendProjectionToBase_of_length_lt s t h,
      projectionToBase_congr t hsub, hp1]
    simp
theorem appendIdeal_zero : s.appendIdeal t 0 = I.comap (s.appendToBlowupSequenceData t).isoZero.hom := by
  rw [appendIdeal_of_le_length s t (Nat.zero_le _), s.ideal_zero, appendToBlowupSequenceData_isoObjZero_hom]
  exact (AlgebraicGeometry.Scheme.IdealSheafData.comap_comp ..).symm
theorem map_comap_eqToHom_comp {A B C : Scheme.{u}} (h : A = B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    (L.map (fun D => D.comap g)).map (fun D => D.comap (eqToHom h)) =
      L.map (fun D => D.comap (eqToHom h ≫ g)) := by
  subst h
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
theorem appendBoundary_zero :
    s.appendBoundary t 0 = E.map (fun D => D.comap (s.appendToBlowupSequenceData t).isoZero.hom) := by
  rw [appendBoundary_of_le_length s t (Nat.zero_le _), appendToBlowupSequenceData_isoObjZero_hom, s.boundary_zero]
  exact map_comap_eqToHom_comp (appendToBlowupSequenceData_schemeAt_of_le_length s t (Nat.zero_le _))
    s.toBlowupSequenceData.isoZero.hom E
theorem center_support_subset_orderAtLeastLocus_appendIdeal (hinv : ComapIsoInvariance.{u}) (i : ℕ)
    (hi : i < (s.appendToBlowupSequenceData t).length) :
    (((s.appendToBlowupSequenceData t).center i).support : Set ↥((s.appendToBlowupSequenceData t).obj i)) ⊆
      orderAtLeastLocus (s.appendIdeal t i) m := by
  have hi' : i < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := hi
  have hcomp : ∀ (V W T : Scheme.{u}) (f : V ⟶ W) (g : W ⟶ T) (J : T.IdealSheafData),
      J.comap (f ≫ g) = (J.comap g).comap f := by
    intro V W T f g J
    simp only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have key : ∀ (A B : Scheme.{u}) (hAB : A = B) (C K : B.IdealSheafData),
      ((C.support : Set ↥B) ⊆ orderAtLeastLocus K m) →
      (((C.comap (eqToHom hAB)).support : Set ↥A) ⊆ orderAtLeastLocus (K.comap (eqToHom hAB)) m) := by
    intro A B hAB C K h
    subst hAB
    simpa only [eqToHom_refl, AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h
  have keyIso : ∀ (A B : Scheme.{u}) (e : A ≅ B) (C : A.IdealSheafData) (K : B.IdealSheafData),
      ((C.support : Set ↥A) ⊆ orderAtLeastLocus (K.comap e.hom) m) →
      (((C.comap e.inv).support : Set ↥B) ⊆ orderAtLeastLocus K m) := by
    intro A B e C K h
    have hK : (K.comap e.hom).comap e.inv = K := by
      rw [← hcomp, e.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
    have h2 : orderAtLeastLocus ((K.comap e.hom).comap e.inv) m
        = ⇑e.inv.base ⁻¹' orderAtLeastLocus (K.comap e.hom) m :=
      hinv.coSupport_comap e.symm (K.comap e.hom) m
    rw [hK] at h2
    have hsupp : ((C.comap e.inv).support : Set ↥B) = ⇑e.inv.base ⁻¹' (C.support : Set ↥A) := by
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    rw [hsupp, h2]
    exact Set.preimage_mono h
  rcases lt_trichotomy i s.toBlowupSequenceData.length with h | h | h
  · rw [appendToBlowupSequenceData_center_of_lt_length s t h, appendIdeal_of_le_length s t (le_of_lt h)]
    exact key _ _ (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_of_lt h)) (s.toBlowupSequenceData.center i) (s.ideal i)
      (s.center_order i h)
  · subst h
    have ht0 : 0 < t.toBlowupSequenceData.length := by omega
    have hb := t.center_order 0 ht0
    rw [t.ideal_zero] at hb
    have hbase := keyIso _ _ t.toBlowupSequenceData.isoZero (t.toBlowupSequenceData.center 0)
      (s.ideal s.toBlowupSequenceData.length) hb
    rw [appendToBlowupSequenceData_center_length s t,
      appendIdeal_of_le_length s t (le_refl s.toBlowupSequenceData.length)]
    exact key _ _ (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_refl s.toBlowupSequenceData.length))
      ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv)
      (s.ideal s.toBlowupSequenceData.length) hbase
  · have hsub : i - s.toBlowupSequenceData.length < t.toBlowupSequenceData.length := by omega
    rw [appendToBlowupSequenceData_center_of_length_lt s t h, appendIdeal_of_length_lt s t h]
    exact key _ _ (appendToBlowupSequenceData_schemeAt_of_length_lt s t h)
      (t.toBlowupSequenceData.center (i - s.toBlowupSequenceData.length))
      (t.ideal (i - s.toBlowupSequenceData.length))
      (t.center_order (i - s.toBlowupSequenceData.length) hsub)
theorem smooth_center_comp_appendProjectionToBase (hinv : ComapIsoInvariance.{u}) (i : ℕ)
    (hi : i < (s.appendToBlowupSequenceData t).length) :
    AlgebraicGeometry.Smooth
      (((s.appendToBlowupSequenceData t).center i).subschemeι ≫ s.appendProjectionToBase t i ≫ p) := by
  have hi' : i < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := hi
  rcases lt_trichotomy i s.toBlowupSequenceData.length with h | h | h
  · rw [appendProjectionToBase_of_le_length s t (le_of_lt h), appendToBlowupSequenceData_center_of_lt_length s t h]
    have hA := hinv.smooth_comap (s.proj i ≫ p)
      (eqToIso (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_of_lt h))) (s.toBlowupSequenceData.center i)
      (s.center_smooth i h)
    simpa only [eqToIso.hom, Category.assoc] using hA
  · subst h
    have ht0 : 0 < t.toBlowupSequenceData.length := by omega
    have hsm := t.center_smooth 0 ht0
    rw [t.proj_zero] at hsm
    have hT := hinv.smooth_comap
      (t.toBlowupSequenceData.isoZero.hom ≫ s.proj s.toBlowupSequenceData.length ≫ p)
      t.toBlowupSequenceData.isoZero.symm (t.toBlowupSequenceData.center 0) hsm
    simp only [Iso.symm_hom, Iso.inv_hom_id_assoc] at hT
    rw [appendProjectionToBase_of_le_length s t (le_refl s.toBlowupSequenceData.length), appendToBlowupSequenceData_center_length s t]
    have hB := hinv.smooth_comap (s.proj s.toBlowupSequenceData.length ≫ p)
      (eqToIso (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_refl s.toBlowupSequenceData.length)))
      ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv) hT
    simpa only [eqToIso.hom, Category.assoc] using hB
  · rw [appendProjectionToBase_of_length_lt s t h, appendToBlowupSequenceData_center_of_length_lt s t h]
    have hC := hinv.smooth_comap
      (t.proj (i - s.toBlowupSequenceData.length) ≫ s.proj s.toBlowupSequenceData.length ≫ p)
      (eqToIso (appendToBlowupSequenceData_schemeAt_of_length_lt s t h))
      (t.toBlowupSequenceData.center (i - s.toBlowupSequenceData.length))
      (t.center_smooth (i - s.toBlowupSequenceData.length) (by omega))
    simpa only [eqToIso.hom, Category.assoc] using hC
theorem comap_comap_hom_inv {A B : Scheme.{u}} (e : A ≅ B)
    (D : B.IdealSheafData) : (D.comap e.hom).comap e.inv = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
theorem map_comap_hom_map_comap_inv {A B : Scheme.{u}} (e : A ≅ B)
    (F : List B.IdealSheafData) :
    ((F.map fun D => D.comap e.hom).map fun D => D.comap e.inv) = F := by
  induction F with
  | nil => rfl
  | cons D L ih => simp only [List.map_cons, ih, comap_comap_hom_inv]
theorem hasStrictNormalCrossingsWith_comap_eqToHom {K : Type u} [Field K] {A B : Scheme.{u}}
    (h : A = B) (q : B ⟶ Spec (CommRingCat.of K)) (Z : B.IdealSheafData)
    (F : List B.IdealSheafData) (hZ : HasStrictNormalCrossingsWith q Z F) :
    HasStrictNormalCrossingsWith (eqToHom h ≫ q) (Z.comap (eqToHom h))
      (F.map fun D => D.comap (eqToHom h)) := by
  subst h
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using hZ
theorem hasStrictNormalCrossingsWith_comap_iso_inv {K : Type u} [Field K] {A B : Scheme.{u}}
    (hinv : ComapIsoInvariance.{u}) (e : A ≅ B) (q : B ⟶ Spec (CommRingCat.of K))
    (Z : A.IdealSheafData) (F : List B.IdealSheafData)
    (hZ : HasStrictNormalCrossingsWith (e.hom ≫ q) Z (F.map fun D => D.comap e.hom)) :
    HasStrictNormalCrossingsWith q (Z.comap e.inv) F := by
  have h2 := hinv.hasSNCWith_comap (e.hom ≫ q) e.symm Z (F.map fun D => D.comap e.hom) hZ
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc, map_comap_hom_map_comap_inv e F] at h2
  exact h2
theorem hasStrictNormalCrossingsWith_appendBoundary (hinv : ComapIsoInvariance.{u}) (i : ℕ)
    (hi : i < (s.appendToBlowupSequenceData t).length) :
    HasStrictNormalCrossingsWith (s.appendProjectionToBase t i ≫ p) ((s.appendToBlowupSequenceData t).center i)
      (s.appendBoundary t i) := by
  have hlen : i < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := hi
  rcases lt_trichotomy i s.toBlowupSequenceData.length with h | h | h
  · rw [appendProjectionToBase_of_le_length s t (le_of_lt h), appendToBlowupSequenceData_center_of_lt_length s t h,
      appendBoundary_of_le_length s t (le_of_lt h)]
    simp only [Category.assoc]
    exact hasStrictNormalCrossingsWith_comap_eqToHom (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_of_lt h)) (s.proj i ≫ p)
      (s.toBlowupSequenceData.center i) (s.boundary i) (s.center_snc i h)
  · subst h
    have ht : 0 < t.toBlowupSequenceData.length := by omega
    have H0 := t.center_snc 0 ht
    rw [t.proj_zero, t.boundary_zero] at H0
    have H1 := hasStrictNormalCrossingsWith_comap_iso_inv hinv t.toBlowupSequenceData.isoZero
      (s.proj s.toBlowupSequenceData.length ≫ p) (t.toBlowupSequenceData.center 0)
      (s.boundary s.toBlowupSequenceData.length) H0
    rw [appendProjectionToBase_of_le_length s t (le_refl s.toBlowupSequenceData.length), appendToBlowupSequenceData_center_length s t,
      appendBoundary_of_le_length s t (le_refl s.toBlowupSequenceData.length)]
    simp only [Category.assoc]
    exact hasStrictNormalCrossingsWith_comap_eqToHom
      (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_refl s.toBlowupSequenceData.length))
      (s.proj s.toBlowupSequenceData.length ≫ p)
      ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv)
      (s.boundary s.toBlowupSequenceData.length) H1
  · have hsub : i - s.toBlowupSequenceData.length < t.toBlowupSequenceData.length := by omega
    rw [appendProjectionToBase_of_length_lt s t h, appendToBlowupSequenceData_center_of_length_lt s t h, appendBoundary_of_length_lt s t h]
    simp only [Category.assoc]
    exact hasStrictNormalCrossingsWith_comap_eqToHom (appendToBlowupSequenceData_schemeAt_of_length_lt s t h)
      (t.proj (i - s.toBlowupSequenceData.length) ≫ s.proj s.toBlowupSequenceData.length ≫ p)
      (t.toBlowupSequenceData.center (i - s.toBlowupSequenceData.length))
      (t.boundary (i - s.toBlowupSequenceData.length))
      (t.center_snc (i - s.toBlowupSequenceData.length) hsub)
theorem comap_comap_inv_hom {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
theorem exceptionalIdeal_pow_mul_comap_eqToHom {A A' B B' : Scheme.{u}} (eA : A = A')
    (eB : B = B') (g : A' ⟶ B') (Z J : B'.IdealSheafData) (J' : A'.IdealSheafData) (n : ℕ)
    (h : Blowup.exceptionalIdeal g Z ^ n * J' = J.comap g) :
    Blowup.exceptionalIdeal (eqToHom eA ≫ g ≫ eqToHom eB.symm) (Z.comap (eqToHom eB)) ^ n *
        J'.comap (eqToHom eA) =
      (J.comap (eqToHom eB)).comap (eqToHom eA ≫ g ≫ eqToHom eB.symm) := by
  subst eA
  subst eB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  exact h
theorem exceptionalIdeal_pow_mul_appendIdeal_succ (_hinv : ComapIsoInvariance.{u}) (i : ℕ)
    (hi : i < (s.appendToBlowupSequenceData t).length) :
    Blowup.exceptionalIdeal ((s.appendToBlowupSequenceData t).map i) ((s.appendToBlowupSequenceData t).center i) ^ m *
        s.appendIdeal t (i + 1) =
      (s.appendIdeal t i).comap ((s.appendToBlowupSequenceData t).map i) := by
  have hi' : i < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := hi
  rcases lt_trichotomy i s.toBlowupSequenceData.length with h | h | h
  · have h1 : i + 1 ≤ s.toBlowupSequenceData.length := h
    rw [appendToBlowupSequenceData_blowupMorphism_of_lt_length s t h, appendToBlowupSequenceData_center_of_lt_length s t h, appendIdeal_of_le_length s t h1,
      appendIdeal_of_le_length s t (le_of_lt h)]
    exact exceptionalIdeal_pow_mul_comap_eqToHom (appendToBlowupSequenceData_schemeAt_succ_of_lt_length s t h)
      (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_of_lt h)) (s.toBlowupSequenceData.map i) (s.toBlowupSequenceData.center i)
      (s.ideal i) (s.ideal (i + 1)) m (s.ideal_succ i h)
  · subst h
    have ht0 : 0 < t.toBlowupSequenceData.length := by omega
    have hExceptional : Blowup.exceptionalIdeal (t.toBlowupSequenceData.map 0 ≫ t.toBlowupSequenceData.isoZero.hom)
        ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv) ^ m * t.ideal 1 =
        (s.ideal s.toBlowupSequenceData.length).comap
          (t.toBlowupSequenceData.map 0 ≫ t.toBlowupSequenceData.isoZero.hom) := by
      rw [Blowup.exceptionalIdeal_eq_comap,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        comap_comap_inv_hom t.toBlowupSequenceData.isoZero (t.toBlowupSequenceData.center 0),
        ← t.ideal_zero]
      simpa only [Blowup.exceptionalIdeal_eq_comap, zero_add] using t.ideal_succ 0 ht0
    rw [appendToBlowupSequenceData_blowupMorphism_length s t, appendToBlowupSequenceData_center_length s t,
      appendIdeal_length_succ s t, appendIdeal_of_le_length s t (le_refl s.toBlowupSequenceData.length),
      ← Category.assoc (t.toBlowupSequenceData.map 0) t.toBlowupSequenceData.isoZero.hom]
    exact exceptionalIdeal_pow_mul_comap_eqToHom (appendToBlowupSequenceData_schemeAt_length_succ s t)
      (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_refl s.toBlowupSequenceData.length))
      (t.toBlowupSequenceData.map 0 ≫ t.toBlowupSequenceData.isoZero.hom)
      ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv)
      (s.ideal s.toBlowupSequenceData.length) (t.ideal 1) m hExceptional
  · have h1 : s.toBlowupSequenceData.length < i + 1 := by omega
    have hsub : i - s.toBlowupSequenceData.length < t.toBlowupSequenceData.length := by omega
    have hidx : s.appendIdeal t (i + 1) =
        (t.ideal (i - s.toBlowupSequenceData.length + 1)).comap
          (eqToHom (appendToBlowupSequenceData_schemeAt_succ_of_length_lt s t h)) := by
      rw [appendIdeal_of_length_lt s t h1]
      exact comap_eqToHom_congr (fun n => t.toBlowupSequenceData.obj n)
        (fun n => t.ideal n) (by omega) (appendToBlowupSequenceData_schemeAt_of_length_lt s t h1)
        (appendToBlowupSequenceData_schemeAt_succ_of_length_lt s t h)
    rw [appendToBlowupSequenceData_blowupMorphism_of_length_lt s t h, appendToBlowupSequenceData_center_of_length_lt s t h, hidx, appendIdeal_of_length_lt s t h]
    exact exceptionalIdeal_pow_mul_comap_eqToHom (appendToBlowupSequenceData_schemeAt_succ_of_length_lt s t h)
      (appendToBlowupSequenceData_schemeAt_of_length_lt s t h)
      (t.toBlowupSequenceData.map (i - s.toBlowupSequenceData.length))
      (t.toBlowupSequenceData.center (i - s.toBlowupSequenceData.length))
      (t.ideal (i - s.toBlowupSequenceData.length))
      (t.ideal (i - s.toBlowupSequenceData.length + 1)) m
      (t.ideal_succ (i - s.toBlowupSequenceData.length) hsub)
theorem map_strictTransform_comap_eqToHom {A A' B B' : Scheme.{u}}
    (hA : A = A') (hB : B = B') (f : A' ⟶ B') (Z : B'.IdealSheafData)
    (Lst : List B'.IdealSheafData) (Lst1 : List A'.IdealSheafData)
    (hL : Lst1 = Lst.map (Blowup.strictTransform f Z) ++ [Blowup.exceptionalIdeal f Z]) :
    Lst1.map (fun D => D.comap (eqToHom hA)) =
      (Lst.map (fun D => D.comap (eqToHom hB))).map
          (Blowup.strictTransform (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))) ++
        [Blowup.exceptionalIdeal (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))] := by
  subst hA
  subst hB
  subst hL
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
theorem map_strictTransform_comp_iso_hom (hinv : ComapIsoInvariance.{u}) {A B C : Scheme.{u}}
    (f : A ⟶ B) (e : B ≅ C) (Z : B.IdealSheafData) (Lst : List C.IdealSheafData)
    (Lst1 : List A.IdealSheafData)
    (hL1 : Lst1 = (Lst.map (fun D => D.comap e.hom)).map (Blowup.strictTransform f Z) ++
      [Blowup.exceptionalIdeal f Z]) :
    Lst1 = Lst.map (Blowup.strictTransform (f ≫ e.hom) (Z.comap e.inv)) ++
      [Blowup.exceptionalIdeal (f ≫ e.hom) (Z.comap e.inv)] := by
  have hZ : (Z.comap e.inv).comap e.hom = Z := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have hfun : (Blowup.strictTransform f Z) ∘ (fun D : C.IdealSheafData => D.comap e.hom) =
      Blowup.strictTransform (f ≫ e.hom) (Z.comap e.inv) := by
    funext D
    show Blowup.strictTransform f Z (D.comap e.hom) =
      Blowup.strictTransform (f ≫ e.hom) (Z.comap e.inv) D
    rw [hinv.strictTransform_comap f e (Z.comap e.inv) D, hZ]
  have hexc : Blowup.exceptionalIdeal (f ≫ e.hom) (Z.comap e.inv) = Blowup.exceptionalIdeal f Z := by
    rw [Blowup.exceptionalIdeal_eq_comap, Blowup.exceptionalIdeal_eq_comap,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hZ]
  rw [hL1, List.map_map, hfun, hexc]
theorem appendBoundary_succ (hinv : ComapIsoInvariance.{u}) (i : ℕ)
    (hi : i < (s.appendToBlowupSequenceData t).length) :
    s.appendBoundary t (i + 1) =
      (s.appendBoundary t i).map
          (Blowup.strictTransform ((s.appendToBlowupSequenceData t).map i) ((s.appendToBlowupSequenceData t).center i)) ++
        [Blowup.exceptionalIdeal ((s.appendToBlowupSequenceData t).map i) ((s.appendToBlowupSequenceData t).center i)] := by
  have hi' : i < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := hi
  rcases lt_trichotomy i s.toBlowupSequenceData.length with h | h | h
  · have h1 : i + 1 ≤ s.toBlowupSequenceData.length := by omega
    rw [appendBoundary_of_le_length s t h1, appendBoundary_of_le_length s t (le_of_lt h),
      appendToBlowupSequenceData_blowupMorphism_of_lt_length s t h, appendToBlowupSequenceData_center_of_lt_length s t h]
    exact map_strictTransform_comap_eqToHom (appendToBlowupSequenceData_schemeAt_succ_of_lt_length s t h)
      (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_of_lt h)) (s.toBlowupSequenceData.map i) (s.toBlowupSequenceData.center i)
      (s.boundary i) (s.boundary (i + 1)) (s.boundary_succ i h)
  · subst h
    have ht0 : 0 < t.toBlowupSequenceData.length := by omega
    have hbs : t.boundary 1 =
        (t.boundary 0).map
            (Blowup.strictTransform (t.toBlowupSequenceData.map 0) (t.toBlowupSequenceData.center 0)) ++
          [Blowup.exceptionalIdeal (t.toBlowupSequenceData.map 0) (t.toBlowupSequenceData.center 0)] :=
      t.boundary_succ 0 ht0
    have hL1 : t.boundary 1 =
        ((s.boundary s.toBlowupSequenceData.length).map
            (fun D => D.comap t.toBlowupSequenceData.isoZero.hom)).map
            (Blowup.strictTransform (t.toBlowupSequenceData.map 0) (t.toBlowupSequenceData.center 0)) ++
          [Blowup.exceptionalIdeal (t.toBlowupSequenceData.map 0) (t.toBlowupSequenceData.center 0)] := by
      rw [hbs, t.boundary_zero]
    have hb1 := map_strictTransform_comp_iso_hom hinv (t.toBlowupSequenceData.map 0) t.toBlowupSequenceData.isoZero
      (t.toBlowupSequenceData.center 0) (s.boundary s.toBlowupSequenceData.length) (t.boundary 1) hL1
    rw [appendBoundary_length_succ s t,
      appendBoundary_of_le_length s t (le_refl s.toBlowupSequenceData.length),
      appendToBlowupSequenceData_blowupMorphism_length s t, appendToBlowupSequenceData_center_length s t,
      ← Category.assoc (t.toBlowupSequenceData.map 0) t.toBlowupSequenceData.isoZero.hom]
    exact map_strictTransform_comap_eqToHom (appendToBlowupSequenceData_schemeAt_length_succ s t)
      (appendToBlowupSequenceData_schemeAt_of_le_length s t (le_refl s.toBlowupSequenceData.length))
      (t.toBlowupSequenceData.map 0 ≫ t.toBlowupSequenceData.isoZero.hom)
      ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv)
      (s.boundary s.toBlowupSequenceData.length) (t.boundary 1) hb1
  · have hlt : i - s.toBlowupSequenceData.length < t.toBlowupSequenceData.length := by omega
    have hsucc : s.toBlowupSequenceData.length < i + 1 := by omega
    have hidx : i + 1 - s.toBlowupSequenceData.length = i - s.toBlowupSequenceData.length + 1 := by omega
    rw [appendBoundary_of_length_lt s t hsucc, appendBoundary_of_length_lt s t h,
      appendToBlowupSequenceData_blowupMorphism_of_length_lt s t h, appendToBlowupSequenceData_center_of_length_lt s t h,
      map_comap_eqToHom_congr (A := (s.appendToBlowupSequenceData t).obj (i + 1))
        (F := t.toBlowupSequenceData.obj) t.boundary
        (i + 1 - s.toBlowupSequenceData.length) (i - s.toBlowupSequenceData.length + 1) hidx
        (appendToBlowupSequenceData_schemeAt_of_length_lt s t hsucc) (appendToBlowupSequenceData_schemeAt_succ_of_length_lt s t h)]
    exact map_strictTransform_comap_eqToHom (appendToBlowupSequenceData_schemeAt_succ_of_length_lt s t h)
      (appendToBlowupSequenceData_schemeAt_of_length_lt s t h) (t.toBlowupSequenceData.map (i - s.toBlowupSequenceData.length))
      (t.toBlowupSequenceData.center (i - s.toBlowupSequenceData.length))
      (t.boundary (i - s.toBlowupSequenceData.length))
      (t.boundary (i - s.toBlowupSequenceData.length + 1))
      (t.boundary_succ (i - s.toBlowupSequenceData.length) hlt)
def append (hinv : ComapIsoInvariance.{u}) : MarkedBlowupSequenceData p I m E where
  toBlowupSequenceData := s.appendToBlowupSequenceData t
  proj := s.appendProjectionToBase t
  proj_zero := appendProjectionToBase_zero s t
  proj_succ := appendProjectionToBase_succ s t
  ideal := s.appendIdeal t
  boundary := s.appendBoundary t
  ideal_zero := appendIdeal_zero s t
  boundary_zero := appendBoundary_zero s t
  center_order := fun i hi => center_support_subset_orderAtLeastLocus_appendIdeal s t hinv i hi
  center_smooth := fun i hi => smooth_center_comp_appendProjectionToBase s t hinv i hi
  center_snc := fun i hi => hasStrictNormalCrossingsWith_appendBoundary s t hinv i hi
  ideal_succ := fun i hi => exceptionalIdeal_pow_mul_appendIdeal_succ s t hinv i hi
  boundary_succ := fun i hi => appendBoundary_succ s t hinv i hi
end MarkedBlowupSequenceData
end FunctorialResolution.EmbeddedResolution
end


