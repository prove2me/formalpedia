-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.triv_and_not_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:47:46.665484+00:00
-- url     : https://prove2.me/submissions/7044fe3f-0dc9-46ab-80d9-cf982fdab8ac

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_c0.hex_d3.Thm_GlobalTheory_AbLaw_LbSheafModel_triv_noChart
import Theorems.hex_60.hex_61.Thm_GlobalTheory_AbLaw_LbSheafModel_not_exists_of_subsingleton
import Theorems.hex_e5.hex_94.Thm_GlobalTheory_AbLaw_triv_trivLB
import Theorems.hex_04.hex_ed.Thm_GlobalTheory_LB_SheafModel_subsingleton_of_isEmpty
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
theorem _root_.solution [Nonempty X] :
    Triv (noChart X) ∧ ¬ Nonempty (lbSheaf (noChart X) ≅ unitMod X) := by
  refine ⟨triv_noChart, fun ⟨e⟩ => ?_⟩
  have : IsEmpty (noChart X).ι := inferInstanceAs (IsEmpty PEmpty)
  obtain ⟨e'⟩ := (lbSheaf.triv_iff (Inh.trivLB_isLB X)).1 (triv_trivLB X)
  exact not_exists_of_subsingleton _ (SheafModel.subsingleton_of_isEmpty (L := noChart X))
    ⟨_, Inh.trivLB_isLB X, ⟨e' ≪≫ e.symm⟩⟩
end GlobalTheory.AbLaw.LbSheafModel
