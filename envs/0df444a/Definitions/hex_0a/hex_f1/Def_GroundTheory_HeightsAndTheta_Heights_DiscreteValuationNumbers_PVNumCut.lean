-- Prove2me | Definitions.hex_0a.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVNumCut
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVNumCut
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T01:37:45.933797+00:00
-- url     : https://prove2.me/theorems/0af126d1-289b-441b-8a9f-2e3f80ea09df
-- title:
--   PVNum Cut
-- statement:
--   Definitions and structural lemmas for PVNum Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PVNumCut.lean

import Mathlib
import Definitions.hex_24.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_DivisorIdealBotUniformiser
import Definitions.hex_c3.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealCorresp
import Definitions.hex_92.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealSurj
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_3e.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealMultiHomog
import Definitions.hex_9e.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialCycleEval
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
universe u
end GroundTheory.Heights₂.Heights.NumbersDVR


