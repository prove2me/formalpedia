-- Prove2me | Definitions.hex_e6.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesSUIff_172eced74ecd2d8f
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesSUIff_172eced74ecd2d8f
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:15:37.48738+00:00
-- url     : https://prove2.me/theorems/e61a8afd-b270-5aae-ad09-2d4b4c66f2f3
-- title:
--   Discrete Series SUIff
-- statement:
--   Definitions and structural lemmas for Discrete Series SUIff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/DiscreteSeriesSUIff.lean

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.Published
open GlobalTheory.DSSU
def DiscreteSeriesSU : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ ε : Fin n → Bool, ∃ F : Fam n, ParamS ε F ∧ ExhaustS ε F
end GlobalTheory.Published


