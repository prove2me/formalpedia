-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.softOK_hTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T09:48:27.405866+00:00
-- url     : https://prove2.me/submissions/5559bdea-fa42-47ad-9857-0e3b7b1557f4

import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Definitions.hex_00.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopKeyFormSelfSoft
import Theorems.hex_14.hex_9c.Thm_Formalism_MainNotions_ColumnSystems_Pf_hTop_pol
import Theorems.hex_ad.hex_88.Thm_Formalism_MainNotions_ColumnSystems_Pf_hTop_nd
import Theorems.hex_be.hex_83.Thm_Formalism_MainNotions_ColumnSystems_Pf_hTop_inA
import Theorems.hex_e9.hex_eb.Thm_Formalism_MainNotions_ColumnSystems_Pf_hTop_lift
import Theorems.hex_52.hex_39.Thm_Formalism_MainNotions_ColumnSystems_Pf_hTop_ord
import Theorems.hex_97.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_of_exact
import Theorems.hex_4e.hex_b1.Thm_Formalism_MainNotions_ColumnSystems_Pf_identity_lift_mem_Pol
import Theorems.hex_bb.hex_fd.Thm_Formalism_MainNotions_ColumnSystems_Pf_ndHom_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (w : O) (x : X.TT) : SoftOK w (hTop O X x) 1 (hTop O X x) (dgH x) where
  fac := IsFac.of_exact (e := 1) (r := 0) (hTop_inA x) (fun g hg => hTop_ord w x g hg) le_rfl (hTop_inA x)
    ((inA_iff_wj w).2 (wjSub w 0).zero_mem) (by
      have := hTop_lift w x
      rw [smul_zero, add_zero, pow_one]
      exact this)
  sgHom := ndHom_iff.2 (hTop_nd x)
  liftPol := identity_lift_mem_Pol _ (hTop_pol x)
  sgPol := hTop_pol x
end Formalism.MainNotions.ColumnSystems.Pf
