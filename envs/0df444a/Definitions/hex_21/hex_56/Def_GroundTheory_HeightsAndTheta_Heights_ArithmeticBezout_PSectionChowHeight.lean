-- Prove2me | Definitions.hex_21.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionChowHeight
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionChowHeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T05:26:01.162475+00:00
-- url     : https://prove2.me/theorems/215617e9-3a07-42de-b9ce-c369792cc44f
-- title:
--   PSection Chow Height
-- statement:
--   Definitions and structural lemmas for PSection Chow Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionChowHeight.lean

import Mathlib
import Definitions.hex_b1.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionChowHeight
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_30.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ArchOfPlacesEmbedding
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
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
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt)
namespace SectionChowHeight
variable {n : ℕ}
end SectionChowHeight
end GroundTheory.Heights₂.Heights


