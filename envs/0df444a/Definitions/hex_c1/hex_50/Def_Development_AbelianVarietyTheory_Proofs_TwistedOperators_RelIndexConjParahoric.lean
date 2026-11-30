-- Prove2me | Definitions.hex_c1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexConjParahoric
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexConjParahoric
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:12:18.638258+00:00
-- url     : https://prove2.me/theorems/c150788e-1a2f-533d-aa65-eb4158ca6c8c
-- title:
--   Rel Index Conj Parahoric
-- statement:
--   Definitions and structural lemmas for Rel Index Conj Parahoric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexConjParahoric.lean

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_50.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMulMatrixVolumeOpenSubgroupIntegralGLStatement
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockVolumeProdStatement
import Definitions.hex_18.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixEntrywiseProductMeasureUniformizerPowerBoxStatement
import Definitions.hex_4a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwiseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition
namespace GlobalTheory.ParahoricConjugateOpen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.ParahoricConjugateOpen


