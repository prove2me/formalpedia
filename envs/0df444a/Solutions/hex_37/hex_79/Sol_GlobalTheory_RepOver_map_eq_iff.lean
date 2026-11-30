-- Prove2me | solution 1 for GlobalTheory.RepOver.map_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:05:58.900621+00:00
-- url     : https://prove2.me/submissions/dc1be660-bfa2-48ba-88d3-f62fcb3d6298

import Mathlib
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_21.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOfZariskiSheafOpenChartsLargeStatement
import Definitions.hex_23.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOver
import Theorems.hex_f0.hex_16.Thm_GlobalTheory_RepOver_el_inj
import Theorems.hex_5b.hex_84.Thm_GlobalTheory_RepOver_map_el

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.RepOver
variable {S : Scheme.{0}} (F : (Over S)ᵒᵖ ⥤ Type 1)
namespace GlobalTheory.RepOver
theorem _root_.solution {Y V V' : Over S} (a : Y ⟶ V) (b : Y ⟶ V')
    (v : F.obj (op V)) (v' : F.obj (op V')) :
    (tot F).map a.left.op (el F v) = (tot F).map b.left.op (el F v') ↔
      F.map a.op v = F.map b.op v' := by
  rw [map_el, map_el]
  exact ⟨el_inj F, fun h => by rw [h]⟩
end GlobalTheory.RepOver
