-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveFormNonvanishing_proof_2e11c4fd38ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:26:18.487847+00:00
-- url     : https://prove2.me/submissions/8d011177-e363-41f2-beca-433b3e38fdb8

import Mathlib
import Definitions.hex_f4.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveFormNonvanishing
import Definitions.hex_61.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveDegree
import Definitions.hex_c2.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBigIffGenDeg
import Definitions.hex_e3.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveFormNonvanishing
import Theorems.hex_73.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveFormNonvanishing_eval__multiHomog_1fe78cf20cba
import Theorems.hex_72.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_charZero_of_isArithVar_aad0679e600e
import Theorems.hex_6e.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_coord_ne_zero_of_isArithVar_97cc3665c955
import Theorems.hex_f6.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CoordCurveDegree_exists_ptOf_2ca38ad1a588


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
namespace CurveFormNonvanishing
theorem _root_.solution : CurveFormNonvanishing.Statement := by
  intro K _ ι _ Ω _ y d g hP hg hgy z hz
  have := HilbertSamuel.BigIffGenDeg.charZero_of_isArithVar hP
  choose c hc using HilbertSamuel.BigIffGenDeg.coord_ne_zero_of_isArithVar hP
  obtain ⟨φ, hφ, hzc⟩ := IndefiniteRowSideFullHecke.HeightsSet.CoordCurveDegree.exists_ptOf hP hc hz

  have hF : eval₂ (Int.castRingHom _) (IndefiniteRowSideFullHecke.HeightsSet.CoordCurveDegree.ratioF y c) g ≠ 0 := by
    intro h0
    have h := congrArg (algebraMap (blockFnField y) Ω) h0
    rw [map_zero, eval₂_comp_left] at h
    have hy := CurveFormNonvanishing.eval₂_multiHomog (Int.castRingHom Ω) hg c y hc
    have e : eval₂ ((algebraMap (blockFnField y) Ω).comp (Int.castRingHom _))
        (algebraMap _ Ω ∘ IndefiniteRowSideFullHecke.HeightsSet.CoordCurveDegree.ratioF y c) g =
        eval₂ (Int.castRingHom Ω) (fun p ↦ y p / y ⟨p.1, c p.1⟩) g := by
      congr 1
    rw [e] at h
    rw [h, mul_zero] at hy
    exact hgy (by rw [aeval_def, algebraMap_int_eq, hy])

  have hpt : eval₂ (Int.castRingHom ℂ) (IndefiniteRowSideFullHecke.HeightsSet.CoordCurveDegree.ptOf y c φ) g ≠ 0 := by
    have h := (map_ne_zero_iff (φ : blockFnField y →+* ℂ) φ.toRingHom.injective).mpr hF
    rw [eval₂_comp_left] at h
    convert h using 2
    · exact RingHom.ext_int _ _
    · rfl
  rw [eval_map, CurveFormNonvanishing.eval₂_multiHomog (Int.castRingHom ℂ) hg c z hzc]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hzc k)) ?_
  have e : (fun p ↦ z p / z ⟨p.1, c p.1⟩) = IndefiniteRowSideFullHecke.HeightsSet.CoordCurveDegree.ptOf y c φ := by
    rw [hφ]
    funext p
    rw [div_eq_inv_mul]
  rw [e]
  exact hpt
end CurveFormNonvanishing
end GroundTheory.Heights₂.Heights.Targets
