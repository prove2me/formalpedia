-- Prove2me | Definitions.hex_e0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentEqLatticeUnipotentCoordsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentEqLatticeUnipotentCoordsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T20:10:48.838038+00:00
-- url     : https://prove2.me/theorems/e0129995-b92f-5124-9dd2-877892dfb304
-- title:
--   Integral Unipotent Eq Lattice Unipotent Coords Statement
-- statement:
--   Definitions and structural lemmas for Integral Unipotent Eq Lattice Unipotent Coords Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentEqLatticeUnipotentCoordsStatement.lean

import Mathlib
import Definitions.hex_52.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentEqLatticeUnipotentCoords
import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar


