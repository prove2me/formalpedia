-- Prove2me | Definitions.hex_e7.hex_c8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SingleBlowup
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SingleBlowup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T14:26:12.822498+00:00
-- url     : https://prove2.me/theorems/e7c86c33-6d0d-5a10-9b04-1334bcf01181
-- title:
--   Single Blowup
-- statement:
--   Definitions and structural lemmas for Single Blowup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedBlowupSequence/SingleBlowup.lean

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Theorems.hex_89.hex_c2.Thm_FunctorialResolution_Blowup_blowup_isBlowupAlongIdealSheaf_proj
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
open Classical in
noncomputable def residualByPow {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ) : Y.IdealSheafData :=
  if h : ∃ B : Y.IdealSheafData, F ^ m * B = A then h.choose else ⊤
theorem pow_mul_residualByPow {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ)
    (h : ∃ B : Y.IdealSheafData, F ^ m * B = A) : F ^ m * residualByPow A F m = A := by
  have hx : residualByPow A F m = h.choose := dif_pos h
  rw [hx]
  exact h.choose_spec
theorem map_comap_id_list_idealSheafData {X : Scheme.{u}} (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]
def singleBlowupScheme {X : Scheme.{u}} (Z : X.IdealSheafData) : ℕ → Scheme.{u}
  | 0 => X
  | (_ + 1) => Blowup.blowup Z
def singleBlowupMap {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, singleBlowupScheme Z (i + 1) ⟶ singleBlowupScheme Z i
  | 0 => Blowup.blowup.proj Z
  | (_ + 1) => 𝟙 (Blowup.blowup Z)
def singleBlowupCenter {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, (singleBlowupScheme Z i).IdealSheafData
  | 0 => Z
  | (_ + 1) => ⊤
def singleBlowupProj {X : Scheme.{u}} (Z : X.IdealSheafData) : ∀ i : ℕ, singleBlowupScheme Z i ⟶ X
  | 0 => 𝟙 X
  | (_ + 1) => Blowup.blowup.proj Z
def singleBlowupResidualIdeal {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (singleBlowupScheme Z i).IdealSheafData
  | 0 => I.comap (𝟙 X)
  | (_ + 1) => residualByPow (I.comap (Blowup.blowup.proj Z)) (Z.comap (Blowup.blowup.proj Z)) m
def singleBlowupBoundary {X : Scheme.{u}} (Z : X.IdealSheafData) (E : List X.IdealSheafData) :
    ∀ i : ℕ, List (singleBlowupScheme Z i).IdealSheafData
  | 0 => E.map (fun D => D.comap (𝟙 X))
  | (_ + 1) =>
      E.map (Blowup.strictTransform (Blowup.blowup.proj Z) Z) ++ [Blowup.exceptionalIdeal (Blowup.blowup.proj Z) Z]
theorem isBlowupAlongIdealSheaf_singleBlowupMap {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) (hi : i < 1) :
    Blowup.IsBlowupAlongIdealSheaf (singleBlowupMap Z i) (singleBlowupCenter Z i) := by
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show Blowup.IsBlowupAlongIdealSheaf (Blowup.blowup.proj Z) Z
  exact Blowup.blowup.isBlowupAlongIdealSheaf_proj Z
def singleBlowupSequenceData {X : Scheme.{u}} (Z : X.IdealSheafData) : BlowupSequenceData X where
  length := 1
  obj := singleBlowupScheme Z
  map := singleBlowupMap Z
  isoZero := Iso.refl X
  center := singleBlowupCenter Z
  isBlowup := fun i hi => isBlowupAlongIdealSheaf_singleBlowupMap Z i hi
theorem singleBlowupProj_succ {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) :
    singleBlowupProj Z (i + 1) = singleBlowupMap Z i ≫ singleBlowupProj Z i := by
  cases i with
  | zero =>
      show Blowup.blowup.proj Z = Blowup.blowup.proj Z ≫ 𝟙 X
      exact (Category.comp_id _).symm
  | succ j =>
      show Blowup.blowup.proj Z = 𝟙 (Blowup.blowup Z) ≫ Blowup.blowup.proj Z
      exact (Category.id_comp _).symm
theorem singleBlowupCenter_support_subset_orderAtLeastLocus {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (hord : (Z.support : Set ↥X) ⊆ orderAtLeastLocus I m) :
    ∀ i : ℕ, i < 1 →
      ((singleBlowupCenter Z i).support : Set ↥(singleBlowupScheme Z i)) ⊆ orderAtLeastLocus (singleBlowupResidualIdeal I Z m i) m := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show (Z.support : Set ↥X) ⊆ orderAtLeastLocus (I.comap (𝟙 X)) m
  rw [Scheme.IdealSheafData.comap_id]
  exact hord
theorem smooth_singleBlowupCenter_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData)
    (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) :
    ∀ i : ℕ, i < 1 →
      AlgebraicGeometry.Smooth ((singleBlowupCenter Z i).subschemeι ≫ singleBlowupProj Z i ≫ p) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show AlgebraicGeometry.Smooth (Z.subschemeι ≫ 𝟙 X ≫ p)
  rw [Category.id_comp]
  exact hsm
theorem hasStrictNormalCrossingsWith_singleBlowupCenter {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hsnc : HasStrictNormalCrossingsWith p Z E) :
    ∀ i : ℕ, i < 1 →
      HasStrictNormalCrossingsWith (singleBlowupProj Z i ≫ p) (singleBlowupCenter Z i) (singleBlowupBoundary Z E i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show HasStrictNormalCrossingsWith (𝟙 X ≫ p) Z (E.map (fun D => D.comap (𝟙 X)))
  rw [map_comap_id_list_idealSheafData E, Category.id_comp]
  exact hsnc
theorem exceptionalIdeal_pow_mul_singleBlowupResidualIdeal_succ {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (hdiv : ∃ B : (Blowup.blowup Z).IdealSheafData,
      (Z.comap (Blowup.blowup.proj Z)) ^ m * B = I.comap (Blowup.blowup.proj Z)) :
    ∀ i : ℕ, i < 1 →
      Blowup.exceptionalIdeal (singleBlowupMap Z i) (singleBlowupCenter Z i) ^ m * singleBlowupResidualIdeal I Z m (i + 1) =
        (singleBlowupResidualIdeal I Z m i).comap (singleBlowupMap Z i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show Blowup.exceptionalIdeal (Blowup.blowup.proj Z) Z ^ m *
      residualByPow (I.comap (Blowup.blowup.proj Z)) (Z.comap (Blowup.blowup.proj Z)) m =
    (I.comap (𝟙 X)).comap (Blowup.blowup.proj Z)
  rw [Blowup.exceptionalIdeal_eq_comap, Scheme.IdealSheafData.comap_id]
  exact pow_mul_residualByPow _ _ _ hdiv
theorem singleBlowupBoundary_succ {X : Scheme.{u}} (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    ∀ i : ℕ, i < 1 →
      singleBlowupBoundary Z E (i + 1) =
        (singleBlowupBoundary Z E i).map (Blowup.strictTransform (singleBlowupMap Z i) (singleBlowupCenter Z i)) ++
          [Blowup.exceptionalIdeal (singleBlowupMap Z i) (singleBlowupCenter Z i)] := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show E.map (Blowup.strictTransform (Blowup.blowup.proj Z) Z) ++ [Blowup.exceptionalIdeal (Blowup.blowup.proj Z) Z] =
      (E.map (fun D => D.comap (𝟙 X))).map (Blowup.strictTransform (Blowup.blowup.proj Z) Z) ++
        [Blowup.exceptionalIdeal (Blowup.blowup.proj Z) Z]
  rw [map_comap_id_list_idealSheafData E]
namespace MarkedBlowupSequenceData
def ofSingleBlowup {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (Z : X.IdealSheafData)
    (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (hsnc : HasStrictNormalCrossingsWith p Z E)
    (hord : (Z.support : Set ↥X) ⊆ orderAtLeastLocus I m)
    (hdiv : ∃ B : (Blowup.blowup Z).IdealSheafData,
      (Z.comap (Blowup.blowup.proj Z)) ^ m * B = I.comap (Blowup.blowup.proj Z)) :
    MarkedBlowupSequenceData p I m E where
  toBlowupSequenceData := singleBlowupSequenceData Z
  proj := singleBlowupProj Z
  proj_zero := rfl
  proj_succ := fun i => singleBlowupProj_succ Z i
  ideal := singleBlowupResidualIdeal I Z m
  boundary := singleBlowupBoundary Z E
  ideal_zero := rfl
  boundary_zero := rfl
  center_order := singleBlowupCenter_support_subset_orderAtLeastLocus I Z m hord
  center_smooth := smooth_singleBlowupCenter_of_smooth Z hsm
  center_snc := hasStrictNormalCrossingsWith_singleBlowupCenter Z E hsnc
  ideal_succ := exceptionalIdeal_pow_mul_singleBlowupResidualIdeal_succ I Z m hdiv
  boundary_succ := singleBlowupBoundary_succ Z E
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {Z : X.IdealSheafData}
  (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) (hsnc : HasStrictNormalCrossingsWith p Z E)
  (hord : (Z.support : Set ↥X) ⊆ orderAtLeastLocus I m)
  (hdiv : ∃ B : (Blowup.blowup Z).IdealSheafData,
    (Z.comap (Blowup.blowup.proj Z)) ^ m * B = I.comap (Blowup.blowup.proj Z))
end MarkedBlowupSequenceData
end FunctorialResolution.EmbeddedResolution


