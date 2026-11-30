-- Prove2me | solution 1 for Formalism.IndefR.Datum.Brg.bridgeLarge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:36.947716+00:00
-- url     : https://prove2.me/submissions/971700ed-3e9a-468e-b60a-e7a779bc6078

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Theorems.hex_20.hex_ff.Thm_Formalism_IndefR_Datum_Brg_large_gen
import Theorems.hex_0d.hex_89.Thm_Formalism_IndefR_Datum_Brg_large_act
import Theorems.hex_4b.hex_f4.Thm_Formalism_IndefR_Datum_Brg_cA_inc
import Theorems.hex_2a.hex_3b.Thm_Formalism_IndefR_Datum_Brg_GG_GI
import Theorems.hex_bf.hex_8a.Thm_Formalism_IndefR_Datum_Brg_GI_herm
import Theorems.hex_77.hex_4d.Thm_Formalism_IndefR_Datum_Brg_GG_herm
import Theorems.hex_45.hex_6b.Thm_Formalism_IndefR_Datum_Brg_inv_GI
import Theorems.hex_83.hex_51.Thm_Formalism_IndefR_Datum_Brg_trace_cA
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (hxi : star D.host.xi0 = -D.host.xi0) : BridgeLarge D := by
  intro S T hr
  refine ⟨fun x y => ?_, fun g h x => ?_⟩
  · have : hHom T S (toTWlarge S T y) (toTWlarge S T x) = cA D (hO S T x y) := by
      unfold hHom; rw [if_pos hr.le]
      exact large_gen (cA D) cA_cA (GG S) (GI S) (GG T) (GG_GI S) (GI_herm S) (GG_herm T) x y
    unfold symplO sympl
    rw [this, ← trace_cA (incA D D.host.xi0 * hO S T x y), map_mul, cA_inc, hxi, map_neg, neg_mul, map_neg]
  · unfold actHom; rw [if_pos hr.le]
    have k := inv_GI S g⁻¹
    rw [inv_inv] at k
    exact large_act (cA D) (GI S) _ _ _ k x
end Formalism.IndefR.Datum.Brg
