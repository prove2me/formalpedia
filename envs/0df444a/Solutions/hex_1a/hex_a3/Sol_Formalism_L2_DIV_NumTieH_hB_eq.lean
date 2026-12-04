-- Prove2me | solution 1 for Formalism.L2.DIV.NumTieH.hB_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:26:38.121196+00:00
-- url     : https://prove2.me/submissions/2523ef89-de14-4475-9593-d07781246be1

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_52.hex_3a.Thm_Formalism_L2_DIV_ofRecord_La
import Theorems.hex_39.hex_ea.Thm_Formalism_L2_DIV_ofRecord_kerPlace
import Theorems.hex_8a.hex_9f.Thm_Formalism_L2_DIV_tauPl_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.NumTieH
open Formalism.BasicNotions Formalism.L2.DIV Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
namespace Formalism.L2.DIV.NumTieH
theorem _root_.solution (hDel : D.s.Del = (Del : ℚ)) (C : ℝ) (u : D.what₂.Word) (j : ℕ) :
    (ofRecord D L Del h0).hB C (letterOf D L Del h0 u) j = DV.kernelPlaceMeanBound D L C u j := by
  have s : (∑ z : Bool × HH D, (ofRecord D L Del h0).kerPlace (letterOf D L Del h0 u) j z) =
      ∑ ρ : D.what₂.Tau, DV.kerPlace D L u j ρ :=
    (Finset.sum_congr rfl (fun z _ => ofRecord_kerPlace D L Del h0 hDel u j z)).trans
      ((tauPl_bijective D).sum_comp (fun ρ => DV.kerPlace D L u j ρ))
  have e : (ofRecord D L Del h0).hB C (letterOf D L Del h0 u) j =
      (∑ z : Bool × HH D, (ofRecord D L Del h0).kerPlace (letterOf D L Del h0 u) j z) +
        C * (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * (ofRecord D L Del h0).La +
        C * (D.R.f : ℝ) * (D.R.m : ℝ) ^ 3 * (D.R.N D.R.m : ℝ) ^ 2 * L.sc.L := rfl
  rw [e, s, ofRecord_La]
  rfl
end Formalism.L2.DIV.NumTieH
