-- Prove2me | Definitions.hex_f2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharTieTrueCols
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharTieTrueCols
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T11:34:08.716703+00:00
-- url     : https://prove2.me/theorems/f2c1f918-07c4-5923-bc19-98b68f9ab912
-- title:
--   Char Tie True Cols
-- statement:
--   Definitions and structural lemmas for Char Tie True Cols, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CharTieTrueCols.lean

import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightWith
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


