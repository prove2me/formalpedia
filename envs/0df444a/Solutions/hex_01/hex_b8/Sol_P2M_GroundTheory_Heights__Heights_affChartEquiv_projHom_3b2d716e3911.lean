-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_affChartEquiv_projHom_3b2d716e3911
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:08:17.938148+00:00
-- url     : https://prove2.me/submissions/1a2ee513-29c2-4504-a2de-38227ffb9991

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
import Theorems.hex_19.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_linPoly_tailProj_19884eac1c73
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (e : ℕ) (a : MvPolynomial (Fin e) ℂ) :
    affChartEquiv e (projHom (affChartIdeal e) (tailProj e) a) = a := by
  have h : (affChartEquiv e : _ →+* MvPolynomial (Fin e) ℂ).comp
      (projHom (affChartIdeal e) (tailProj e)).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc : (finSuccEquiv ℂ e) (C c) = algebraMap ℂ _ c := (finSuccEquiv ℂ e).commutes c
      simp [affChartEquiv, projHom, pullback, Polynomial.quotientSpanXSubCAlgEquiv_mk, hc,
        Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    · intro i
      simp [affChartEquiv, projHom, pullback, linPoly_tailProj,
        Polynomial.quotientSpanXSubCAlgEquiv_mk, finSuccEquiv_X_succ]
  exact RingHom.congr_fun h a
end GroundTheory.Heights₂.Heights
