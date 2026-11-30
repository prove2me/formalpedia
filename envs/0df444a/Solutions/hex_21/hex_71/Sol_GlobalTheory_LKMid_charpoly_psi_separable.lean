-- Prove2me | solution 1 for GlobalTheory.LKMid.charpoly_psi_separable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:02.715614+00:00
-- url     : https://prove2.me/submissions/f828c3a6-bdf3-425a-8243-bba454d66919

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyPsiEqMapMinpoly
import Theorems.hex_8c.hex_1c.Thm_GlobalTheory_LKMid_charpoly_psi_eq_map_minpoly
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip Polynomial
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid
namespace GlobalTheory.LKMid
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : InfinitePlace G.F) (g : G.C),
    (minpoly G.F g).natDegree = G.n → (minpoly G.F g).Separable → (G.psi v g).charpoly.Separable := by
  intro p _ G v g hdeg hsep
  rw [charpoly_psi_eq_map_minpoly G v g hdeg]
  exact hsep.map
end GlobalTheory.LKMid
