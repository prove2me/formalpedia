-- Prove2me | Definitions.hex_b7.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagModelJoinLeft
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagModelJoinLeft
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:54:17.994163+00:00
-- url     : https://prove2.me/theorems/b797ebdb-9415-554a-b451-a03e12aebf49
-- title:
--   PTwin Flag Model Join Left
-- statement:
--   Definitions and structural lemmas for PTwin Flag Model Join Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagModelJoinLeft.lean

import Mathlib
import Definitions.hex_60.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ExSub
import Definitions.hex_3f.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerTail
import Definitions.hex_85.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisSide
import Definitions.hex_27.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (joinCoord pullDeg liftVar assocDeg assocVar FlagModel)
namespace FlagModelJoinLeftAlt
variable {K K' K₂ : Type} {ι : K → Type} {ι' : K' → Type} {ι₂ : K₂ → Type}
end FlagModelJoinLeftAlt
end GroundTheory.Heights₂.Heights.NumbersDVR


