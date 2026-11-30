-- Prove2me | Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
-- name    : Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T20:15:18.111941+00:00
-- url     : https://prove2.me/theorems/854cbdc1-c72b-5190-b32c-4657c9d0f71f
-- title:
--   Height Bound Ge Fourth Power Rank
-- statement:
--   Definitions and structural lemmas for Height Bound Ge Fourth Power Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean

import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.BasicNotions
def D7.NodeGap (D : D7) (h : ℝ) : Prop :=
  ∀ (u : D.what₂.Word) (τ : D.what₂.Tau) (j : ℕ) (hj : j + 1 < D.R.m),
    h ≤ (((D.hcW u τ).b ⟨j + 1, hj⟩ - (D.hcW u τ).b ⟨j, by omega⟩ : ℚ) : ℝ)
end Formalism.BasicNotions


