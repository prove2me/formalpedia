-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.triv_pull_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:47:50.632102+00:00
-- url     : https://prove2.me/submissions/c2cf351c-f6d4-4187-b3f6-816c7827b68a

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_4b.hex_ba.Thm_GlobalTheory_AbLaw_lbSheaf_triv_pull_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {M : LB X} (hM : M.IsLB) (i : M.ι) : Triv (M.pull (M.U i).ι) :=
  (lbSheaf.triv_pull_iff hM _).2
    ⟨((Scheme.Modules.restrictFunctorIsoPullback (M.U i).ι).app _).symm ≪≫
      (lbSheaf.chartIso hM i).symm⟩
end GlobalTheory.AbLaw.LbSheafModel
