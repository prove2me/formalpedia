-- Prove2me | Definitions.hex_a1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsPrimeWeightSizesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsPrimeWeightSizesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T14:06:58.515412+00:00
-- url     : https://prove2.me/theorems/a10db0bd-8ef9-5c96-81fc-96b92bda9ff3
-- title:
--   True Columns Prime Weight Sizes Statement
-- statement:
--   Definitions and structural lemmas for True Columns Prime Weight Sizes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueColumnsPrimeWeightSizesStatement.lean

import Mathlib
import Definitions.hex_4a.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsPrimeWeightSizes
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


