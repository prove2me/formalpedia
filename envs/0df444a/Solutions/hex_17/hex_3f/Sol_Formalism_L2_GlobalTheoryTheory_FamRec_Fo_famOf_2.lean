-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.Fo_famOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:05:51.489541+00:00
-- url     : https://prove2.me/submissions/95555d66-188e-4ed7-8408-f4ef17fe8005

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_c4.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lE_eq
import Theorems.hex_b6.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sum_SOf
import Theorems.hex_cc.hex_44.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_sz_eq__056179ff5697
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4f.hex_45.Thm_Formalism_MainNotions_Lnk_sum_lifts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
variable (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hm : D.R.m = m) : (famOf L m A).Fo = L.Fo := by
  show 2 * ∑ j : Fin m, ∑ z ∈ SOf L, LChain2.lE z * L.F (j.val + 1) (plB D z) = _
  unfold SizeData₂.Fo
  rw [Lnk.sum_lifts D m hm (fun j => ∑ w ∈ L.supp, SizeData₂.sz w (L.F j w)), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h := sum_SOf L (fun w => SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) * L.F (j.val + 1) w)
    (fun w hw => by rw [L.F_supp _ w hw, mul_zero])
  rw [Finset.sum_congr rfl (fun z _ => by rw [lE_eq D z]), h, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun w _ => (sz_eq' w _).symm)
end Formalism.L2.GlobalTheoryTheory.FamRec
