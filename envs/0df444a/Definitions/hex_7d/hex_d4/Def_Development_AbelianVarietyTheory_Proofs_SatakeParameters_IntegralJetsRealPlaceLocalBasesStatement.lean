-- Prove2me | Definitions.hex_7d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralJetsRealPlaceLocalBasesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralJetsRealPlaceLocalBasesStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:09:46.92889+00:00
-- url     : https://prove2.me/theorems/7dd453db-0e51-5ffc-8feb-7576c2ac58ec
-- title:
--   Integral Jets Real Place Local Bases Statement
-- statement:
--   Definitions and structural lemmas for Integral Jets Real Place Local Bases Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralJetsRealPlaceLocalBasesStatement.lean

import Mathlib
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralJetsRealPlaceLocalBases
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


