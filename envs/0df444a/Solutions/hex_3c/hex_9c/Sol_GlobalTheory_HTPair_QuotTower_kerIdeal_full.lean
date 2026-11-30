-- Prove2me | solution 1 for GlobalTheory.HTPair.QuotTower.kerIdeal_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:18.088539+00:00
-- url     : https://prove2.me/submissions/6fb31767-515f-4b07-8e84-a3b2c4b9aafd

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Theorems.hex_f4.hex_42.Thm_GlobalTheory_PDiv_kerIdeal_comp_of_surjective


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
open Coalgebra
open GlobalTheory GlobalTheory.HTPair
open GlobalTheory.PDiv
attribute [instance] QuotTower.commRing QuotTower.hopf QuotTower.cocomm QuotTower.finite
  QuotTower.projective
namespace GlobalTheory.HTPair
namespace QuotTower
theorem _root_.solution {p : ℕ} {O : Type} [CommRing O] (G : PDivGroup p O) (m : ℕ) :
    kerIdeal ((QuotTower.full G).j m) = torsionIdeal O (G.A (m + 1)) p := by
  change kerIdeal (G.mulP m) = _
  rw [← kerIdeal_comp_of_surjective _ (G.res_surjective m), G.mulP_comp_res]
end QuotTower
end GlobalTheory.HTPair
