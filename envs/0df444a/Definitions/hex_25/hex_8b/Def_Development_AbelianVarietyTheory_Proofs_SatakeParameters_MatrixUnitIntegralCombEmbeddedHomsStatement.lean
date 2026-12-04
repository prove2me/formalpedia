-- Prove2me | Definitions.hex_25.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixUnitIntegralCombEmbeddedHomsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixUnitIntegralCombEmbeddedHomsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:17:27.42415+00:00
-- url     : https://prove2.me/theorems/258b4e6f-2ded-514f-9fd5-385de594c249
-- title:
--   Matrix Unit Integral Comb Embedded Homs Statement
-- statement:
--   Definitions and structural lemmas for Matrix Unit Integral Comb Embedded Homs Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MatrixUnitIntegralCombEmbeddedHomsStatement.lean

import Mathlib
import Definitions.hex_24.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixUnitIntegralCombEmbeddedHoms
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_f1.hex_f8.Def_Formalism_GaussJetBounds_StatementN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric Classical
open Formalism.DworkPowerSeriesWeights (JetsIntegral)


