-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.coordIdeal_singleton_le_restrictIdeal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:56:32.802062+00:00
-- url     : https://prove2.me/submissions/6ef82f8b-a1b2-48cf-87cb-a2fda7d81c5a

import Mathlib
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_47.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_FormallyEtaleCoordinates
import Definitions.hex_c4.hex_9e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_JacobianCriterion
import Definitions.hex_14.hex_fc.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_LocalParameters
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_a0.hex_e1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactCoordinate
import Theorems.hex_ab.hex_4e.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_ideal_eq_map_appLE
import Theorems.hex_db.hex_79.Thm_P2M_RH_AlgebraicGeometry_Scheme_IdealSheafData_comap_ofIdealTop_bf5846d67e16db07
import Theorems.hex_ba.hex_19.Thm_AlgebraicGeometry_Scheme_IdealSheafData_ofIdealTop_ideal_top
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_3e.hex_0b.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordIdeal_eq_comap_coordSubspaceIdeal
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
import Theorems.hex_bc.hex_52.Thm_FunctorialResolution_EmbeddedResolution_coordSubspaceIdeal_eq_ofIdealTop_span_coord
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_c6.hex_e7.Thm_P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_comap___a4ce28546e44
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.coordBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.inducedBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.tensorKaehlerBasis_mapBaseChange
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.maxContactIdeal_eq_derivIdealSheafIterate


section
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
namespace FunctorialResolution.EmbeddedResolution
private theorem presheaf_map_op_eq_map_op {X : Scheme.{u}} {A B : X.Opens} (f g : B ⟶ A) :
    X.presheaf.map f.op = X.presheaf.map g.op := by
  rw [Subsingleton.elim f g]
private theorem topIso_hom_comp_inv {X : Scheme.{u}} (U : X.Opens) :
    (U.topIso.hom.hom).comp (U.topIso.inv.hom) = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]
private theorem topIso_inv_comp_hom {X : Scheme.{u}} (U : X.Opens) :
    (U.topIso.inv.hom).comp (U.topIso.hom.hom) = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]
private theorem appLE_opensι_top_eq_topIso_inv {X : Scheme.{u}} (U : X.Opens)
    (h : (⊤ : (↑U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U) :
    Scheme.Hom.appLE U.ι U ⊤ h = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  exact presheaf_map_op_eq_map_op _ _
private theorem topIso_hom_comp_appLE_ι {X : Scheme.{u}} (U : X.Opens)
    (h : (⊤ : (↑U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U) :
    (U.topIso.hom.hom).comp ((Scheme.Hom.appLE U.ι U ⊤ h).hom) = RingHom.id _ := by
  rw [appLE_opensι_top_eq_topIso_inv]
  exact topIso_hom_comp_inv U
section
end
section
variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
variable [LocallyOfFiniteType p]
variable [CharZero k] [AlgebraicGeometry.Smooth p]
end
end FunctorialResolution.EmbeddedResolution
end

set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : EtaleChart p U n) (j : Fin n) (J : X.IdealSheafData) :
    c.coordIdeal {j} ≤ restrictIdeal J U ↔ c.coord j ∈ J.ideal ⟨U, hU⟩ := by
  have : IsAffine (↑U : Scheme.{u}) := hU
  have htop : IsAffineOpen (⊤ : (↑U : Scheme.{u}).Opens) := isAffineOpen_top _
  obtain ⟨t, htdef⟩ : ∃ t : Γ((↑U : Scheme.{u}), ⊤), t = (c.map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) := ⟨_, rfl⟩
  have hcoord : c.coord j = U.topIso.hom.hom t := by rw [htdef]; rfl
  rw [EtaleChart.coordIdeal_eq_comap_coordSubspaceIdeal, coordSubspaceIdeal_eq_ofIdealTop_span_coord, restrictIdeal_eq_comap_ι,
    Scheme.IdealSheafData.comap_ofIdealTop]
  simp only [Ideal.map_span, Set.image_singleton, Finset.coe_singleton]
  rw [← htdef]
  constructor
  · intro h
    have h2 := h ⟨⊤, htop⟩
    rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE J U.ι ⟨U, hU⟩ ⟨⊤, htop⟩ (by simp),
      Scheme.IdealSheafData.ofIdealTop_ideal_top] at h2
    have ht := h2 (Ideal.mem_span_singleton_self t)
    have hmem2 := Ideal.mem_map_of_mem (U.topIso.hom.hom) ht
    rw [Ideal.map_map, topIso_hom_comp_appLE_ι U (by simp), Ideal.map_id] at hmem2
    rw [hcoord]
    exact hmem2
  · intro h V
    rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE J U.ι ⟨U, hU⟩ V (by simp),
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.span_le, Set.singleton_subset_iff]
    have hmorph : Scheme.Hom.appLE U.ι U (V : (↑U : Scheme.{u}).Opens) (by simp)
        = U.topIso.inv ≫ (↑U : Scheme.{u}).presheaf.map
          (homOfLE (le_top : (V : (↑U : Scheme.{u}).Opens) ≤ ⊤)).op := by
      rw [← appLE_opensι_top_eq_topIso_inv U (by simp), Scheme.Hom.appLE_map]
    rw [hmorph, CommRingCat.hom_comp, ← Ideal.map_map]
    refine Ideal.mem_map_of_mem _ ?_
    have e2 : U.topIso.inv.hom (c.coord j) = t := by
      rw [hcoord]
      exact DFunLike.congr_fun (topIso_inv_comp_hom U) t
    rw [← e2]
    exact Ideal.mem_map_of_mem _ h
end FunctorialResolution.EmbeddedResolution
