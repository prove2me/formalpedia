-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.degIn_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:58:23.946184+00:00
-- url     : https://prove2.me/submissions/4bacf73e-4efc-48b5-9a9b-391fe0927b7f

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Theorems.hex_55.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_det_toMatrix_mul_det
import Theorems.hex_f4.hex_c7.Thm_GroundTheory_PAdicHodge_PhiModule_isUnit_det_toMatrix
import Theorems.hex_98.hex_52.Thm_GroundTheory_PAdicHodge_PhiModule_det_phiMatrix_reindex
import Theorems.hex_1e.hex_81.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_eq
import Theorems.hex_9a.hex_74.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_mul
import Theorems.hex_ef.hex_bd.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_phi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (v : UnitOrd R φ) [Nontrivial R]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (b : Basis ι R M) (b' : Basis ι' R M)
    (Φ : M →ₛₗ[φ] M) (h : IsPhiModule Φ) : degIn v b Φ h = degIn v b' Φ h := by

  let e : ι' ≃ ι := b'.indexEquiv b
  have hre : degIn v b' Φ h = degIn v (b'.reindex e) Φ h :=
    v.ord_unit_eq _ _ (det_phiMatrix_reindex b' e Φ).symm
  rw [hre]
  set b'' := b'.reindex e
  have hP := isUnit_det_toMatrix b b''
  have hA := (isPhiModule_iff_isUnit_det b Φ).1 h
  have hA' := (isPhiModule_iff_isUnit_det b'' Φ).1 h
  have key : v.ord (hP.mul hA').unit = v.ord (hA.mul (hP.map φ)).unit :=
    v.ord_unit_eq _ _ (det_toMatrix_mul_det b b'' Φ)
  rw [v.ord_unit_mul hP hA', v.ord_unit_mul hA (hP.map φ), v.ord_unit_phi hP] at key
  unfold degIn
  omega
end GroundTheory.PAdicHodge.PhiModule
