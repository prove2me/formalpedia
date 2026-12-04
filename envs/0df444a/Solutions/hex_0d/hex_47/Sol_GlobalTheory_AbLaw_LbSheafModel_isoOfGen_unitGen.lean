-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.isoOfGen_unitGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:55:45.971484+00:00
-- url     : https://prove2.me/submissions/2ba2f08e-d764-48c5-b807-f945db30d62e

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_9a.hex_08.Thm_GlobalTheory_AbLaw_SecOn_coord_congr
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.LbSheafModel
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
namespace GlobalTheory.AbLaw.LbSheafModel
theorem _root_.solution (u : Γ(X, ⊤)ˣ) (s : SecOn (Inh.trivLB X) ⊤) :
    (lbSheaf.isoOfGen (Inh.trivLB_isLB X) (Inh.trivLB_isLB X) (unitGen u)
      (unitGen_isGen u)).hom.app ⊤ s = u.val • s := by
  refine sec_ext fun i => ?_
  have h := SecOn.coord_congr (Inh.trivLB_isLB X) (Inh.trivLB_isLB X) (unitGen u)
    (unitGen_isGen u) s i i le_rfl le_rfl (le_inf le_top le_top)
  rw [rs_self, rs_self] at h
  exact h.trans (congrArg (· * coord s i) (rs_rs _ _ _))
end GlobalTheory.AbLaw.LbSheafModel
