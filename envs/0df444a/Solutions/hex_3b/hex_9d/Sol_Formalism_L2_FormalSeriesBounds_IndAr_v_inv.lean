-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.v_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:22:02.33061+00:00
-- url     : https://prove2.me/submissions/94ffb9f1-d297-4a29-b228-462a1f811c62

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_83.hex_86.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ne_zero_of_v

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
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.IndAr
theorem _root_.solution {x : C} (hx : V.v x = 0) : V.v x⁻¹ = 0 := by
  have h1 : V.v (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ (ne_zero_of_v hx), AddValuation.map_one]
  rwa [AddValuation.map_mul, hx, zero_add] at h1
end Formalism.L2.FormalSeriesBounds.IndAr
