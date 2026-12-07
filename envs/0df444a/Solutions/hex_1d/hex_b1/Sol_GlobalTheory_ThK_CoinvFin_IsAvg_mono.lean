-- Prove2me | solution 1 for GlobalTheory.ThK.CoinvFin.IsAvg.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:35:57.670928+00:00
-- url     : https://prove2.me/submissions/345dd937-13ea-412b-9c7b-cb299487e278

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensional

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
theorem _root_.solution {K K' K'' : Subgroup G} {t : Finset G} (h : IsAvg K K'' t) (hle : K'' ≤ K') : IsAvg K K' t :=
  ⟨h.1, h.2.1, fun V _ φ hφ => h.2.2 V φ fun g k hk => hφ g k (hle hk)⟩
end IsAvg
end GlobalTheory.ThK.CoinvFin
