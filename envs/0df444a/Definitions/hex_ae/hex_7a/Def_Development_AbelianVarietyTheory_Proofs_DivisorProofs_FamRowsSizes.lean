-- Prove2me | Definitions.hex_ae.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamRowsSizes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamRowsSizes
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:38:45.598979+00:00
-- url     : https://prove2.me/theorems/ae7ab853-a039-5582-a035-13bbc17c3939
-- title:
--   Fam Rows Sizes
-- statement:
--   Definitions and structural lemmas for Fam Rows Sizes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamRowsSizes.lean

import Mathlib
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
import Definitions.hex_45.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScaleLargeThree
import Definitions.hex_34.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwoLeOfLogPos
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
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


