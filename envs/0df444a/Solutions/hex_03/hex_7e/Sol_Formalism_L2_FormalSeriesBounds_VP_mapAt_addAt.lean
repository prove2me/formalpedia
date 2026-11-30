-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.mapAt_addAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:35:12.105057+00:00
-- url     : https://prove2.me/submissions/47957852-03c6-4740-bf8f-e98f5055a4f0

import Definitions.hex_18.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffSubstChainRule
import Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
import Theorems.hex_a3.hex_54.Thm_Formalism_L2_FormalSeriesBounds_VP_addAt_subst
import Theorems.hex_e8.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_addAt
import Theorems.hex_a0.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_mapAt
import Theorems.hex_e7.hex_40.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pt
import Theorems.hex_93.hex_51.Thm_Formalism_L2_FormalSeriesBounds_VP_comp_eq_map_at
import Theorems.hex_65.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_pair_substitution
import Theorems.hex_9b.hex_2b.Thm_Formalism_L2_FormalSeriesBounds_VP_mapAt_subst
import Theorems.hex_fa.hex_2e.Thm_Formalism_L2_FormalSeriesBounds_VP_pair_subst_coordinate
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_b8.hex_31.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_addOf_eq__cf4b6669b69a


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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution {ε : Pt C 1 dd} (hε : ∀ i, MvPowerSeries.constantCoeff (ε i) = 0)
    (hadd : comp1 ε (addOf Y.B.G.F (pt C (n := 2) dd 0) (pt C (n := 2) dd 1)) =
      addOf Y.B.G.F (comp1 ε (pt C (n := 2) dd 0)) (comp1 ε (pt C (n := 2) dd 1)))
    {a b : Fin dd → MvPowerSeries τ C} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
    (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) :
    mapAt ε (addAt Y a b) = addAt Y (mapAt ε a) (mapAt ε b) := by
  have h := hadd
  rw [addOf_eq', addOf_eq', comp_eq_map_at, comp_eq_map_at, comp_eq_map_at] at h
  have k0 := cc_pt (C := C) (dd := dd) (0 : Fin 2)
  have k1 := cc_pt (C := C) (dd := dd) (1 : Fin 2)
  have hP := constantCoeff_pair_substitution ha hb
  have e0 : (fun i => MvPowerSeries.subst (P2 a b) (pt C dd (0 : Fin 2) i)) = a := funext fun i => pair_subst_coordinate ha hb 0 i
  have e1 : (fun i => MvPowerSeries.subst (P2 a b) (pt C dd (1 : Fin 2) i)) = b := funext fun i => pair_subst_coordinate ha hb 1 i
  funext i
  have h2 := congrArg (MvPowerSeries.subst (P2 a b)) (congrFun h i)
  rw [mapAt_subst hP ε (cc_addAt Y k0 k1), addAt_subst Y hP (cc_mapAt hε k0) (cc_mapAt hε k1)] at h2
  have e2 : (fun i => MvPowerSeries.subst (P2 a b) (addAt Y (pt C dd (0 : Fin 2)) (pt C dd (1 : Fin 2)) i)) =
      addAt Y a b := by
    funext j
    rw [addAt_subst Y hP k0 k1, e0, e1]
  have e3 : (fun i => MvPowerSeries.subst (P2 a b) (mapAt ε (pt C dd (0 : Fin 2)) i)) = mapAt ε a := by
    funext j
    rw [mapAt_subst hP ε k0, e0]
  have e4 : (fun i => MvPowerSeries.subst (P2 a b) (mapAt ε (pt C dd (1 : Fin 2)) i)) = mapAt ε b := by
    funext j
    rw [mapAt_subst hP ε k1, e1]
  rw [e2, e3, e4] at h2
  exact h2
end Formalism.L2.FormalSeriesBounds.VP
