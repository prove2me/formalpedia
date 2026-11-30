-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.ex_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:52:40.642097+00:00
-- url     : https://prove2.me/submissions/739b2839-5dcb-4502-9c9e-2a6d9cb6434b

import Definitions.hex_05.hex_f6.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinateChangeComp1IntertwinesAction
import Definitions.hex_dc.hex_7c.Def_Formalism_LocalToGlobal_CharacterGerms_ValueEquationOfProjectors
import Theorems.hex_cc.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_exAt
import Theorems.hex_fa.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_VP_l_add_at
import Theorems.hex_47.hex_bf.Thm_Formalism_L2_FormalSeriesBounds_VP_l_exAt
import Theorems.hex_16.hex_68.Thm_Formalism_L2_FormalSeriesBounds_VP_e_lAt
import Theorems.hex_e8.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_addAt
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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution {a b : Fin dd → MvPowerSeries τ C} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
    (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) :
    exAt Y (fun m => a m + b m) = addAt Y (exAt Y a) (exAt Y b) := by
  funext i
  have hP := cc_addAt Y (cc_exAt Y ha) (cc_exAt Y hb)
  rw [← e_lAt Y hP i]
  unfold exAt
  congr 1
  funext m
  show a m + b m = MvPowerSeries.subst (addAt Y (exAt Y a) (exAt Y b)) (l Y m)
  rw [l_add_at Y (cc_exAt Y ha) (cc_exAt Y hb), l_exAt Y ha, l_exAt Y hb]
end Formalism.L2.FormalSeriesBounds.VP
