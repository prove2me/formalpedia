-- Prove2me | Definitions.hex_40.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PReductionModP
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PReductionModP
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:49:02.617386+00:00
-- url     : https://prove2.me/theorems/40a1386a-0b55-5334-bf61-8726825f5976
-- title:
--   PReduction Mod P
-- statement:
--   Definitions and structural lemmas for PReduction Mod P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PReductionModP.lean

import Mathlib
import Definitions.hex_18.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsReductionModP
import Definitions.hex_93.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace ObjectsChow
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
namespace ReductionModP
attribute [local instance] MvPolynomial.gradedAlgebra
end ReductionModP
end ObjectsChow
end GroundTheory.Heights₂.Heights


