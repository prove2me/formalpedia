-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_isAmpleOnModel_projLine_78318a93881a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:24:13.917919+00:00
-- url     : https://prove2.me/submissions/1a9336e9-9d8c-44fa-91d6-8f7b729a77f9

import Mathlib
import Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_0c.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsArithNakaiMoishezon
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_d7.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_fsH_a_259554df0230
import Theorems.hex_77.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_fsH_1caf3ab8f1df
import Theorems.hex_d4.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_zcomb_2c2575cb523a
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open ProjLine
namespace GroundTheory.Heights₂.Heights.Targets
theorem _root_.solution : IsAmpleOnModel (ι := GlobalTheory (Fin 2)) y fsLine1.a := by
  intro e
  refine ⟨(-e ()).toNat, fun n hn => ?_⟩
  obtain ⟨q, w, hw, hg, -⟩ := SmallGenTwist.smallGen_zcomb (ι := GlobalTheory (Fin 2)) y (fsH (GlobalTheory (Fin 2)))
    (SmallGenTwist.smallGen_fsH _) 0 (e () + n).toNat
  have ha : (HermLine.zcomb (fsH (GlobalTheory (Fin 2))) (fsH (GlobalTheory (Fin 2))) ((0 : ℕ) : ℤ)
      (((e () + n).toNat : ℕ) : ℤ)).a = e + (n : ℤ) • fsLine1.a := by
    funext k
    obtain rfl : k = () := rfl
    have h1 : fsLine1.a () = 1 := rfl
    have h2 : (fsH (GlobalTheory (Fin 2))).a () = 1 := by rw [SmallGenTwist.fsH_a]
    simp only [HermLine.zcomb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2]
    omega
  exact ⟨q, w, fun j => ha ▸ hw j, ha ▸ hg⟩
end GroundTheory.Heights₂.Heights.Targets
