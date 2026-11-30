-- Prove2me | solution 1 for Formalism.IndefR.Datum.Brg.bridgeSmall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:38.855001+00:00
-- url     : https://prove2.me/submissions/da149832-1266-4b5c-9083-02134be868ae

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Theorems.hex_0d.hex_40.Thm_Formalism_IndefR_Datum_Brg_small_gen
import Theorems.hex_b4.hex_a6.Thm_Formalism_IndefR_Datum_Brg_small_act
import Theorems.hex_68.hex_1b.Thm_Formalism_IndefR_Datum_Brg_GI_GG
import Theorems.hex_bf.hex_8a.Thm_Formalism_IndefR_Datum_Brg_GI_herm
import Theorems.hex_45.hex_6b.Thm_Formalism_IndefR_Datum_Brg_inv_GI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Datum.Brg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Datum.Brg
theorem _root_.solution : BridgeSmall D := by
  intro S T hr
  refine ⟨fun x y => ?_, fun g h x => ?_⟩
  · have : hHom S T (toTWsmall S T y) (toTWsmall S T x) = hO S T x y := by
      unfold hHom; rw [if_pos hr]
      exact small_gen (cA D) (GG S) (GI S) (GG T) (GI_GG S) (GI_herm S) x y
    unfold symplO sympl; rw [this]
  · unfold actHom; rw [if_pos hr]
    exact small_act (cA D) (GI S) _ _ _ (inv_GI S g) x
end Formalism.IndefR.Datum.Brg
