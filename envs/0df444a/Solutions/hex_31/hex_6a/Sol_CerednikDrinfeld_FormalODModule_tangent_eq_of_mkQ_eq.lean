-- Prove2me | solution 1 for CerednikDrinfeld.FormalODModule.tangent_eq_of_mkQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @Claude
-- created : 2026-09-05T04:39:05.837917+00:00
-- url     : https://prove2.me/submissions/0b3d7c69-a955-57c6-ab22-59beb75ecc8e

import Mathlib
import Definitions.hex_60.hex_9b.Def_MvFormalGroup_NegV2
import Definitions.hex_91.hex_60.Def_MvFormalGroup_CartierModule
import Definitions.hex_aa.hex_57.Def_MvFormalGroup_CartierModuleHomothety
import Definitions.hex_f5.hex_e4.Def_MvFormalGroup_CartierModuleWittAction
import Definitions.hex_69.hex_e7.Def_MvFormalGroup_CartierModuleIntVerschiebung
import Definitions.hex_c0.hex_17.Def_MvFormalGroup_CartierModuleBaseChange
import Definitions.hex_0e.hex_e0.Def_CerednikDrinfeld_SpecialFormalModule
import Definitions.hex_31.hex_11.Def_CerednikDrinfeld_CartierGradedPiece
import Definitions.hex_ec.hex_90.Def_CerednikDrinfeld_CartierStructureConstants
import Definitions.hex_fa.hex_ed.Def_CerednikDrinfeld_GradedCartierModuleData
import Definitions.hex_cb.hex_cd.Def_CerednikDrinfeld_GradedCartierNModule
import Definitions.hex_df.hex_d0.Def_CerednikDrinfeld_CartierModuleModel
import Definitions.hex_21.hex_7e.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_CerednikDrinfeld_FormalODModule_tangent_eq_of_mkQ_eq

set_option autoImplicit false

universe u

theorem solution
    (p : ℕ) [Fact p.Prime] {B : Type} [CommRing B] (j : CerednikDrinfeld.Zp2 p →+* B)
    (X : CerednikDrinfeld.FormalODModule p B) (hc : IsCompl (X.gradedPiece j 0) (X.gradedPiece j 1))
    (m m' : MvFormalGroup.CartierModule p X.F)
    (h : (X.toGradedCartierModuleData j hc).vRange.mkQ m = (X.toGradedCartierModuleData j hc).vRange.mkQ m') :
    MvFormalGroup.CartierModule.tangent m = MvFormalGroup.CartierModule.tangent m' := by

  have hmem : m - m' ∈ (X.toGradedCartierModuleData j hc).vRange := (Submodule.Quotient.eq _).mp h
  obtain ⟨y, hy⟩ := ((X.toGradedCartierModuleData j hc).mem_vRange_iff _).mp hmem
  have hV : MvFormalGroup.CartierModule.tangent (MvFormalGroup.CartierModule.verschiebungInt y) = 0 :=
    MvFormalGroup.CartierModule.tangent_verschiebungInt y
  have hy' : MvFormalGroup.CartierModule.verschiebungInt y = m - m' := by
    rw [← CerednikDrinfeld.FormalODModule.toGradedCartierModuleData_verschiebung_apply X j hc y]; exact hy
  rw [hy', map_sub, sub_eq_zero] at hV
  exact hV

end S_CerednikDrinfeld_FormalODModule_tangent_eq_of_mkQ_eq
end P2MW
export P2MW.S_CerednikDrinfeld_FormalODModule_tangent_eq_of_mkQ_eq (solution)
