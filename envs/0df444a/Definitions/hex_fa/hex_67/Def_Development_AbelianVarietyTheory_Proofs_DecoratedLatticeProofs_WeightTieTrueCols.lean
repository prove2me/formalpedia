-- Prove2me | Definitions.hex_fa.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeightTieTrueCols
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeightTieTrueCols
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:34:47.96494+00:00
-- url     : https://prove2.me/theorems/fa67f94e-67ea-5082-9fe4-6c3e4687d2a8
-- title:
--   Weight Tie True Cols
-- statement:
--   Definitions and structural lemmas for Weight Tie True Cols, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeightTieTrueCols.lean

import Mathlib
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightWith
import Definitions.hex_6f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightTieRec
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
namespace GlobalTheory.CoreHt
end GlobalTheory.CoreHt


