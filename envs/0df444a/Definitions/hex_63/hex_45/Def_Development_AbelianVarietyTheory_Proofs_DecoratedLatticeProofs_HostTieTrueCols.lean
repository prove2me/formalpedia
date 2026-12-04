-- Prove2me | Definitions.hex_63.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HostTieTrueCols
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HostTieTrueCols
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:33:08.956409+00:00
-- url     : https://prove2.me/theorems/6345e35f-1da5-52fc-afc3-419f7e8ce775
-- title:
--   Host Tie True Cols
-- statement:
--   Definitions and structural lemmas for Host Tie True Cols, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HostTieTrueCols.lean

import Mathlib
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightWith
import Definitions.hex_7f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HostFieldsPrimesTies
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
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


