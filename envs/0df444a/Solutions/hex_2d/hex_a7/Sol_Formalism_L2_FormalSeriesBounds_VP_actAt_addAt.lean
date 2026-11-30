-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.actAt_addAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:33:30.916652+00:00
-- url     : https://prove2.me/submissions/91feb764-8e8c-4e28-ab09-282574830060

import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_05.hex_f6.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinateChangeComp1IntertwinesAction
import Theorems.hex_fc.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_VP_coordinateChange_comp1_intertwines_action
import Theorems.hex_b8.hex_31.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_addOf_eq__cf4b6669b69a
import Theorems.hex_bc.hex_94.Thm_Formalism_BaseCaseIdentities_HasWt_add
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_a8.hex_27.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_act
import Theorems.hex_e1.hex_8d.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_add
import Theorems.hex_97.hex_5e.Thm_Formalism_L2_FormalSeriesBounds_VP_actAt_subst
import Theorems.hex_a3.hex_54.Thm_Formalism_L2_FormalSeriesBounds_VP_addAt_subst
import Theorems.hex_dc.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_actAt
import Theorems.hex_e8.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_addAt
import Theorems.hex_e7.hex_40.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pt
import Theorems.hex_65.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_pair_substitution
import Theorems.hex_fa.hex_2e.Thm_Formalism_L2_FormalSeriesBounds_VP_pair_subst_coordinate
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ : Type}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (x : O) {a b : Fin dd → MvPowerSeries τ C} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
    (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) :
    actAt Y x (addAt Y a b) = addAt Y (actAt Y x a) (actAt Y x b) := by
  have h := Y.B.A.hom x
  rw [show Y.B.G.add (pt C (n := 2) dd 0) (pt C (n := 2) dd 1) = addAt Y (pt C dd 0) (pt C dd 1) from addOf_eq' Y _ _,
    show Y.B.G.add (comp1 (Y.B.A.act x) (pt C (n := 2) dd 0)) (comp1 (Y.B.A.act x) (pt C (n := 2) dd 1)) =
      addAt Y (comp1 (Y.B.A.act x) (pt C dd 0)) (comp1 (Y.B.A.act x) (pt C dd 1)) from addOf_eq' Y _ _,
    coordinateChange_comp1_intertwines_action, coordinateChange_comp1_intertwines_action, coordinateChange_comp1_intertwines_action] at h
  have k0 := cc_pt (C := C) (dd := dd) (0 : Fin 2)
  have k1 := cc_pt (C := C) (dd := dd) (1 : Fin 2)
  have hP := constantCoeff_pair_substitution ha hb
  have e0 : (fun i => MvPowerSeries.subst (P2 a b) (pt C dd (0 : Fin 2) i)) = a := funext fun i => pair_subst_coordinate ha hb 0 i
  have e1 : (fun i => MvPowerSeries.subst (P2 a b) (pt C dd (1 : Fin 2) i)) = b := funext fun i => pair_subst_coordinate ha hb 1 i
  funext i
  have h2 := congrArg (MvPowerSeries.subst (P2 a b)) (congrFun h i)
  rw [actAt_subst Y hP (cc_addAt Y k0 k1), addAt_subst Y hP (cc_actAt Y x k0) (cc_actAt Y x k1)] at h2
  have e2 : (fun i => MvPowerSeries.subst (P2 a b) (addAt Y (pt C dd (0 : Fin 2)) (pt C dd (1 : Fin 2)) i)) =
      addAt Y a b := by
    funext j
    rw [addAt_subst Y hP k0 k1, e0, e1]
  have e3 : (fun i => MvPowerSeries.subst (P2 a b) (actAt Y x (pt C dd (0 : Fin 2)) i)) = actAt Y x a := by
    funext j
    rw [actAt_subst Y hP k0, e0]
  have e4 : (fun i => MvPowerSeries.subst (P2 a b) (actAt Y x (pt C dd (1 : Fin 2)) i)) = actAt Y x b := by
    funext j
    rw [actAt_subst Y hP k1, e1]
  rw [e2, e3, e4] at h2
  exact h2
end Formalism.L2.FormalSeriesBounds.VP
