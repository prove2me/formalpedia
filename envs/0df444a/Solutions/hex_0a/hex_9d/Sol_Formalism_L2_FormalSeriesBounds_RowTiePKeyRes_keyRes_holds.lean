-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyRes.keyRes_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:25:26.00341+00:00
-- url     : https://prove2.me/submissions/94cde69e-db89-48bb-bad9-cb4ae319b83d

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_5d.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyRes2
import Theorems.hex_aa.hex_71.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyRes_charP_Kr
import Theorems.hex_63.hex_60.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyRes_red_eq_iff
import Theorems.hex_9c.hex_25.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyRes_red_zero_iff
import Theorems.hex_4c.hex_bd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyRes_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
open RowTiePKey
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
theorem _root_.solution : KeyResSt := by
  intro C _ _ V O _ n d _ K χ hχ hz
  have : Fact V.l.Prime := ⟨V.l_prime⟩
  have : CharP (Kr V) V.l := charP_Kr V
  have hfr : ∀ a x, red (K.em (a + 1)) (K.em_int (a + 1)) x = red (K.em a) (K.em_int a) x ^ V.l := by
    intro a x
    rw [← map_pow, red_eq_iff, map_pow]
    exact K.em_frob a x
  have hker : ∀ z, (∀ a, red (K.em a) (K.em_int a) z = 0) → red χ hχ z = 0 := by
    intro z hzz
    rw [red_zero_iff]
    exact hz z fun a => (red_zero_iff _ _ _).1 (hzz a)
  obtain ⟨c, hc⟩ := core V.l (fun a => red (K.em a) (K.em_int a)) hfr (red χ hχ) hker
  exact ⟨c, fun y => (red_eq_iff _ _ _ _ _ _).1 (hc y)⟩
end Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
