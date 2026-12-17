-- Prove2me | Definitions.hex_7f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationLiftProjectionCompStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationLiftProjectionCompStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:53:40.741385+00:00
-- url     : https://prove2.me/theorems/7f1f49e6-0c20-5490-ad9b-acb422b2132c
-- title:
--   Filtration Lift Projection Comp Statement
-- statement:
--   Definitions and structural lemmas for Filtration Lift Projection Comp Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationLiftProjectionCompStatement.lean

import Mathlib
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationLiftProjectionComp
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameCokernelP
import Definitions.hex_57.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomOfSecSecPowAppChartSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.VB GlobalTheory.LieFilt GlobalTheory.GrFilt
open GlobalTheory.Twist (resM)
open scoped Classical


