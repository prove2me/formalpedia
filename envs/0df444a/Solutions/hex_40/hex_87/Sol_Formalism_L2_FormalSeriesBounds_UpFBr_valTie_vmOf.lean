-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.valTie_vmOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:34:26.07314+00:00
-- url     : https://prove2.me/submissions/70c949df-1a8b-463d-acba-abf34f302595

import Definitions.hex_ef.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrR
import Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
import Theorems.hex_1d.hex_88.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_vmOf_of
import Theorems.hex_f2.hex_21.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_vmOf_l

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open ValuationFitting
variable {C : Type} [Field C] (V : VF C)
variable {V}
variable (V)
variable {V}
variable (V)
variable {V}
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution : ValTie V (vmOf V) := by
  intro x hx
  obtain ⟨t, ht⟩ := exists_real (V := V) hx
  refine ⟨t, ht, ?_⟩
  rw [vmOf_of hx ht, vmOf_l, NNReal.coe_rpow]
end Formalism.L2.FormalSeriesBounds.UpFBr
