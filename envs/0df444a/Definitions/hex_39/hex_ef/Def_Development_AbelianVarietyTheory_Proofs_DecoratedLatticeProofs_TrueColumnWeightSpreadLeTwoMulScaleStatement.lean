-- Prove2me | Definitions.hex_39.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnWeightSpreadLeTwoMulScaleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnWeightSpreadLeTwoMulScaleStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:46:41.987669+00:00
-- url     : https://prove2.me/theorems/39ef1488-a744-5a3b-9e4e-33588b2a614e
-- title:
--   True Column Weight Spread Le Two Mul Scale Statement
-- statement:
--   Definitions and structural lemmas for True Column Weight Spread Le Two Mul Scale Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueColumnWeightSpreadLeTwoMulScaleStatement.lean

import Mathlib
import Definitions.hex_4d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnWeightSpreadLeTwoMulScale
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Core GlobalTheory.Core.Ht2 GlobalTheory.CoreHt
open GlobalTheory.ColumnNormCompare (numDatumOfParameters codeRec plRec)
attribute [local instance] GlobalTheory.Mem.Col2.starE


