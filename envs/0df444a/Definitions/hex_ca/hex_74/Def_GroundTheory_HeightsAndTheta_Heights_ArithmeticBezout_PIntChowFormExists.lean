-- Prove2me | Definitions.hex_ca.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PIntChowFormExists
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PIntChowFormExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-25T09:37:23.182792+00:00
-- url     : https://prove2.me/theorems/ca74e26e-11bb-4b3e-8b56-76fe195b8754
-- title:
--   PInt Chow Form Exists
-- statement:
--   Definitions and structural lemmas for PInt Chow Form Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PIntChowFormExists.lean

import Mathlib
import Definitions.hex_b3.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LinFormOneZero
import Definitions.hex_b7.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsGenericFibreDim
import Definitions.hex_e4.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Assembly
import Definitions.hex_3c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PAffineChartTrdeg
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
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
end ObjectsChow
end GroundTheory.Heights₂.Heights


