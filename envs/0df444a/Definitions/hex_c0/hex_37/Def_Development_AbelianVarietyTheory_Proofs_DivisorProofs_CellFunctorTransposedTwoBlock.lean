-- Prove2me | Definitions.hex_c0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTransposedTwoBlock
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTransposedTwoBlock
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:40:59.272478+00:00
-- url     : https://prove2.me/theorems/c037decc-8235-5617-b81e-326f8a896dcd
-- title:
--   Cell Functor Transposed Two Block
-- statement:
--   Definitions and structural lemmas for Cell Functor Transposed Two Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorTransposedTwoBlock.lean

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Definitions.hex_4f.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeJacquetRepEquivRowStatement
import Definitions.hex_d1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnFalseStatement
import Definitions.hex_73.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnTrueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SmGL.RowOneCell Matrix
open scoped TensorProduct
namespace GlobalTheory.SmGL.RowOneCell
end GlobalTheory.SmGL.RowOneCell


