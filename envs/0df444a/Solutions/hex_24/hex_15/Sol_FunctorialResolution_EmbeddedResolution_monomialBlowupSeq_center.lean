-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.monomialBlowupSeq_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:52:02.552217+00:00
-- url     : https://prove2.me/submissions/e140378f-98c9-4267-81e5-e37eb446da71

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_2c.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_SequencePrefix
import Definitions.hex_f8.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_e7.hex_c8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SingleBlowup
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_c4.hex_76.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialBlowupIteration
import Theorems.hex_ba.hex_85.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_monomialBlowupStep_center_zero
import Theorems.hex_ab.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_monomialBlowupStep_blowupMorphism_zero
import Theorems.hex_ad.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_monomialBlowupStep_projectionToBase_one
import Theorems.hex_a2.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_monomialBlowupStep_ideal_one
import Theorems.hex_35.hex_53.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_monomialBlowupStep_boundary_one
import Theorems.hex_aa.hex_d9.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_monomialBlowupStep_isoObjZero_inv
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_d1.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_controlledTransform_zero
import Theorems.hex_3d.hex_ce.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_blowupMorphism
import Theorems.hex_24.hex_76.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_boundary
import Theorems.hex_8e.hex_c0.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_center
import Theorems.hex_ce.hex_70.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_ideal
import Theorems.hex_42.hex_60.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_length
import Theorems.hex_f4.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_d9.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toBlowupSequenceData
import Theorems.hex_6b.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toSequenceOfBlowups
import Theorems.hex_5b.hex_11.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_IsPrefix_trans
import Theorems.hex_fc.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_length
import Theorems.hex_da.hex_43.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toBlowupSequenceData
import Theorems.hex_a9.hex_17.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toMarkedSequence_length
import Theorems.hex_16.hex_86.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_monomialBlowupIterate_succ
import Theorems.hex_18.hex_06.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_length
import Theorems.hex_22.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_schemeAt_succ
import Theorems.hex_81.hex_b9.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_append
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_61.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_lastIdeal
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_24.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_boundary
import Theorems.hex_65.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_center
import Theorems.hex_13.hex_97.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_ideal
import Theorems.hex_cf.hex_c4.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_length
import Theorems.hex_a4.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_7f.hex_4e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_schemeAt
import Theorems.hex_91.hex_62.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
import Theorems.hex_1c.hex_49.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toMarkedSequence_length
import Theorems.hex_ab.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_exceptionalIdeal_id
import Theorems.hex_58.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_intersectionIdeal_eq_iSup
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_schemeAt_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_lastIdeal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.exceptionalIdeal_id
attribute [local simp] FunctorialResolution.EmbeddedResolution.intersectionIdeal_eq_iSup
attribute [local simp] FunctorialResolution.EmbeddedResolution.maxContactIdeal_eq_derivIdealSheafIterate


attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.monomialBlowupStep_center_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.monomialBlowupStep_blowupMorphism_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.monomialBlowupStep_projectionToBase_one
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.monomialBlowupStep_ideal_one
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.monomialBlowupStep_boundary_one
section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace MarkedBlowupSequenceData
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
end MarkedBlowupSequenceData
section
variable {k : Type u} [Field k] {X : Scheme.{u}}
private theorem comap_eqToHom_self {Y : Scheme.{u}} (q : Y = Y) (Z : Y.IdealSheafData) :
    Z.comap (eqToHom q) = Z := by
  simp
private theorem comap_eqToHom_comp {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C) (hAC : A = C)
    (D : C.IdealSheafData) :
    (D.comap (eqToHom hBC)).comap (eqToHom hAB) = D.comap (eqToHom hAC) := by
  cases hAB
  cases hBC
  simp only [comap_eqToHom_self]
private theorem append_center_eq_appendToBlowupSequenceData_center {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (s : MarkedBlowupSequenceData p I m E)
    (t : MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : ComapIsoInvariance.{u}) (i : ℕ) :
    (s.append t hinv).center i = (s.appendToBlowupSequenceData t).center i :=
  rfl
private theorem blowupAtCenter_center_of_lt {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : ComapIsoInvariance.{u})
    (d : MarkedBlowupSequenceData p I m E) (i : ℕ) (hi : i < d.length)
    (e : (MarkedBlowupSequenceData.blowupAtCenter hinv d).obj i = d.obj i) :
    (MarkedBlowupSequenceData.blowupAtCenter hinv d).center i = (d.center i).comap (eqToHom e) := by
  by_cases h : MarkedBlowupSequenceData.IsAdmissibleCenter d
  · have key : ∀ D : MarkedBlowupSequenceData p I m E,
        D = d.append (MarkedBlowupSequenceData.monomialBlowupStep d h) hinv →
        ∀ eD : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom eD) := by
      rintro D rfl eD
      refine Eq.trans
        (append_center_eq_appendToBlowupSequenceData_center d (MarkedBlowupSequenceData.monomialBlowupStep d h) hinv i) ?_
      exact MarkedBlowupSequenceData.appendToBlowupSequenceData_center_of_lt_length d (MarkedBlowupSequenceData.monomialBlowupStep d h) hi
    exact key (MarkedBlowupSequenceData.blowupAtCenter hinv d)
      (MarkedBlowupSequenceData.blowupAtCenter_eq_append hinv d h) e
  · have hs : MarkedBlowupSequenceData.blowupAtCenter hinv d = d := by
      unfold MarkedBlowupSequenceData.blowupAtCenter
      rw [dif_neg h]
    have key : ∀ D : MarkedBlowupSequenceData p I m E, D = d →
        ∀ eD : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom eD) := by
      rintro D rfl eD
      exact (comap_eqToHom_self eD _).symm
    exact key (MarkedBlowupSequenceData.blowupAtCenter hinv d) hs e
private theorem monomialBlowupIterate_center_of_lt {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : ComapIsoInvariance.{u})
    (d : MarkedBlowupSequenceData p I m E) (i : ℕ) (hi : i < d.length) (j : ℕ) :
    ∀ e : (MarkedBlowupSequenceData.monomialBlowupIterate hinv d j).obj i = d.obj i,
      (MarkedBlowupSequenceData.monomialBlowupIterate hinv d j).center i = (d.center i).comap (eqToHom e) := by
  induction j with
  | zero =>
      intro e
      exact (comap_eqToHom_self e (d.center i)).symm
  | succ j ih =>
      intro e
      have e2 : (MarkedBlowupSequenceData.monomialBlowupIterate hinv d j).obj i = d.obj i :=
        (monomialBlowupIterate_length_le_and_schemeAt_eq hinv d j).2 i (le_of_lt hi)
      have hij : i < (MarkedBlowupSequenceData.monomialBlowupIterate hinv d j).length :=
        lt_of_lt_of_le hi (monomialBlowupIterate_length_le_and_schemeAt_eq hinv d j).1
      have e1 : (MarkedBlowupSequenceData.blowupAtCenter hinv
            (MarkedBlowupSequenceData.monomialBlowupIterate hinv d j)).obj i
          = (MarkedBlowupSequenceData.monomialBlowupIterate hinv d j).obj i :=
        blowupAtCenter_schemeAt_of_le hinv (MarkedBlowupSequenceData.monomialBlowupIterate hinv d j) i (le_of_lt hij)
      refine Eq.trans
        (blowupAtCenter_center_of_lt hinv (MarkedBlowupSequenceData.monomialBlowupIterate hinv d j) i hij e1) ?_
      rw [ih e2]
      exact comap_eqToHom_comp e1 e2 e (d.center i)
private theorem blowupAtCenter_center_of_eq_length {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : ComapIsoInvariance.{u})
    (d : MarkedBlowupSequenceData p I m E) (h : MarkedBlowupSequenceData.IsAdmissibleCenter d) (i : ℕ) (hi : i = d.length)
    (e : (MarkedBlowupSequenceData.blowupAtCenter hinv d).obj i = d.obj d.length) :
    (MarkedBlowupSequenceData.blowupAtCenter hinv d).center i =
      (MarkedBlowupSequenceData.centerAtLast d).comap (eqToHom e) := by
  subst hi
  have key : ∀ D : MarkedBlowupSequenceData p I m E,
      D = d.append (MarkedBlowupSequenceData.monomialBlowupStep d h) hinv →
      ∀ eD : D.obj d.length = d.obj d.length,
        D.center d.length = (MarkedBlowupSequenceData.centerAtLast d).comap (eqToHom eD) := by
    rintro D rfl eD
    have hc : (d.appendToBlowupSequenceData (MarkedBlowupSequenceData.monomialBlowupStep d h)).obj d.length
        = d.obj d.length :=
      MarkedBlowupSequenceData.appendToBlowupSequenceData_schemeAt_of_le_length d (MarkedBlowupSequenceData.monomialBlowupStep d h) (le_refl d.length)
    have e3 : (d.appendToBlowupSequenceData (MarkedBlowupSequenceData.monomialBlowupStep d h)).obj d.length
        = (MarkedBlowupSequenceData.monomialBlowupStep d h).obj 0 :=
      hc.trans (MarkedBlowupSequenceData.monomialBlowupStep_schemeAt_zero d h).symm
    have s1 : (d.append (MarkedBlowupSequenceData.monomialBlowupStep d h) hinv).center d.length
        = (((MarkedBlowupSequenceData.monomialBlowupStep d h).center 0).comap
            (MarkedBlowupSequenceData.monomialBlowupStep d h).isoZero.inv).comap (eqToHom hc) :=
      MarkedBlowupSequenceData.appendToBlowupSequenceData_center_length d (MarkedBlowupSequenceData.monomialBlowupStep d h)
    have s2 : (((MarkedBlowupSequenceData.monomialBlowupStep d h).center 0).comap
            (MarkedBlowupSequenceData.monomialBlowupStep d h).isoZero.inv).comap (eqToHom hc)
        = (((MarkedBlowupSequenceData.monomialBlowupStep d h).center 0).comap
            (eqToHom (MarkedBlowupSequenceData.monomialBlowupStep_schemeAt_zero d h).symm)).comap (eqToHom hc) := by
      rw [MarkedBlowupSequenceData.monomialBlowupStep_isoObjZero_inv]
    have s3 : (((MarkedBlowupSequenceData.monomialBlowupStep d h).center 0).comap
            (eqToHom (MarkedBlowupSequenceData.monomialBlowupStep_schemeAt_zero d h).symm)).comap (eqToHom hc)
        = ((MarkedBlowupSequenceData.monomialBlowupStep d h).center 0).comap (eqToHom e3) :=
      comap_eqToHom_comp hc (MarkedBlowupSequenceData.monomialBlowupStep_schemeAt_zero d h).symm e3
        ((MarkedBlowupSequenceData.monomialBlowupStep d h).center 0)
    have s4 : ((MarkedBlowupSequenceData.monomialBlowupStep d h).center 0).comap (eqToHom e3)
        = (MarkedBlowupSequenceData.centerAtLast d).comap (eqToHom eD) := by
      rw [MarkedBlowupSequenceData.monomialBlowupStep_center_zero]
      rfl
    exact s1.trans (s2.trans (s3.trans s4))
  exact key (MarkedBlowupSequenceData.blowupAtCenter hinv d)
    (MarkedBlowupSequenceData.blowupAtCenter_eq_append hinv d h) e
private theorem center_monomialBlowupIterate_blowupAtCenter_eq {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : ComapIsoInvariance.{u})
    (d : MarkedBlowupSequenceData p I m E) (n : ℕ) (hlen : d.length = n)
    (h : MarkedBlowupSequenceData.IsAdmissibleCenter d) (r : ℕ) (D : MarkedBlowupSequenceData p I m E)
    (hD : D = MarkedBlowupSequenceData.monomialBlowupIterate hinv (MarkedBlowupSequenceData.blowupAtCenter hinv d) r)
    (eD : D.obj n = d.obj d.length) :
    D.center n = (MarkedBlowupSequenceData.centerAtLast d).comap (eqToHom eD) := by
  subst hD
  have hl1 : (MarkedBlowupSequenceData.blowupAtCenter hinv d).length = n + 1 := by
    rw [MarkedBlowupSequenceData.blowupAtCenter_length hinv d h, hlen]
  have hn1 : n < (MarkedBlowupSequenceData.blowupAtCenter hinv d).length := by omega
  have e1 : (MarkedBlowupSequenceData.monomialBlowupIterate hinv
        (MarkedBlowupSequenceData.blowupAtCenter hinv d) r).obj n
      = (MarkedBlowupSequenceData.blowupAtCenter hinv d).obj n :=
    (monomialBlowupIterate_length_le_and_schemeAt_eq hinv (MarkedBlowupSequenceData.blowupAtCenter hinv d) r).2 n
      (le_of_lt hn1)
  have ejunc : (MarkedBlowupSequenceData.blowupAtCenter hinv d).obj n = d.obj d.length :=
    (blowupAtCenter_schemeAt_of_le hinv d n (le_of_eq hlen.symm)).trans (congrArg d.obj hlen.symm)
  rw [monomialBlowupIterate_center_of_lt hinv (MarkedBlowupSequenceData.blowupAtCenter hinv d) n hn1 r e1,
    blowupAtCenter_center_of_eq_length hinv d h n hlen.symm ejunc]
  exact comap_eqToHom_comp e1 ejunc eD (MarkedBlowupSequenceData.centerAtLast d)
end
namespace MarkedBlowupSequenceData
section
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
end
end MarkedBlowupSequenceData
section
variable {k : Type u} [Field k] {X : Scheme.{u}}
end
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {k : Type u} [Field k] {X : Scheme.{u}}
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (hinv : ComapIsoInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n < monomialStallIndex hinv p I m E) :
    (monomialBlowupSeq hinv p I m E).center n =
      (MarkedBlowupSequenceData.centerAtLast
          (MarkedBlowupSequenceData.monomialBlowupIterate hinv (emptyMarkedBlowupSequenceData p I m E) n)).comap
        (eqToHom (monomialBlowupSeq_schemeAt hinv p I m E n (Nat.le_of_lt hn))) := by
  have hlen : (MarkedBlowupSequenceData.monomialBlowupIterate hinv (emptyMarkedBlowupSequenceData p I m E) n).length = n := by
    have h := monomialBlowupIterate_length hinv (emptyMarkedBlowupSequenceData p I m E) n
      (fun j hj => isAdmissibleCenter_of_lt_monomialStallIndex hinv p I m E j (lt_trans hj hn))
    rw [emptyMarkedBlowupSequenceData_length, Nat.zero_add] at h
    exact h
  have hstep : MarkedBlowupSequenceData.IsAdmissibleCenter
      (MarkedBlowupSequenceData.monomialBlowupIterate hinv (emptyMarkedBlowupSequenceData p I m E) n) :=
    isAdmissibleCenter_of_lt_monomialStallIndex hinv p I m E n hn
  have hsplit : monomialStallIndex hinv p I m E
      = (n + 1) + (monomialStallIndex hinv p I m E - (n + 1)) := by
    omega
  have h1 : MarkedBlowupSequenceData.monomialBlowupIterate hinv (emptyMarkedBlowupSequenceData p I m E)
        (monomialStallIndex hinv p I m E)
      = MarkedBlowupSequenceData.monomialBlowupIterate hinv (emptyMarkedBlowupSequenceData p I m E)
          ((n + 1) + (monomialStallIndex hinv p I m E - (n + 1))) := by
    rw [← hsplit]
  have hseq : monomialBlowupSeq hinv p I m E =
      MarkedBlowupSequenceData.monomialBlowupIterate hinv
        (MarkedBlowupSequenceData.blowupAtCenter hinv
          (MarkedBlowupSequenceData.monomialBlowupIterate hinv (emptyMarkedBlowupSequenceData p I m E) n))
        (monomialStallIndex hinv p I m E - (n + 1)) := by
    rw [monomialBlowupSeq_eq_monomialBlowupIterate, h1,
      monomialBlowupIterate_add hinv (emptyMarkedBlowupSequenceData p I m E) (n + 1)
        (monomialStallIndex hinv p I m E - (n + 1)),
      MarkedBlowupSequenceData.monomialBlowupIterate_succ]
  exact center_monomialBlowupIterate_blowupAtCenter_eq hinv
    (MarkedBlowupSequenceData.monomialBlowupIterate hinv (emptyMarkedBlowupSequenceData p I m E) n) n
    hlen hstep (monomialStallIndex hinv p I m E - (n + 1)) (monomialBlowupSeq hinv p I m E) hseq
    (monomialBlowupSeq_schemeAt hinv p I m E n (Nat.le_of_lt hn))
end FunctorialResolution.EmbeddedResolution
