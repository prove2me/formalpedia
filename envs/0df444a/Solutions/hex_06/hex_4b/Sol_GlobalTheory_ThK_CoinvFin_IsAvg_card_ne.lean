-- Prove2me | solution 1 for GlobalTheory.ThK.CoinvFin.IsAvg.card_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:38:50.649559+00:00
-- url     : https://prove2.me/submissions/4a043042-49ff-45a9-b623-6ebaadee27f8

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensional
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology GlobalTheory.PRep
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CoinvFin
variable {G : Type} [Group G]
namespace GlobalTheory.ThK.CoinvFin
namespace IsAvg
theorem _root_.solution {K K' : Subgroup G} {t : Finset G} (h : IsAvg K K' t) : (t.card : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Finset.card_pos.2 h.1).ne'
end IsAvg
end GlobalTheory.ThK.CoinvFin
