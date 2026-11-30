-- Prove2me | Definitions.hex_5c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryGroupCountEqMainTerm
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryGroupCountEqMainTerm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:45:32.820798+00:00
-- url     : https://prove2.me/theorems/5ccc6441-ad57-5871-8ef8-b6c9284cef43
-- title:
--   Definite Unitary Group Count Eq Main Term
-- statement:
--   Definitions and structural lemmas for Definite Unitary Group Count Eq Main Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnitaryGroupCountEqMainTerm.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_1e.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DefiniteFiniteCount
import Definitions.hex_f1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsAutIdemElementary
import Definitions.hex_40.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentIsometryDefiniteEqOne
import Definitions.hex_1b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConjPowOfMulEqOne
import Definitions.hex_61.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalConvolutionOrthogonalProjectorProofStatement
import Definitions.hex_18.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrablePhStatement
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesCoefficientIntegrableMajorantStatement
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRadicalSpanPrimeOfNcardPrimesOverEqFinrankStatement
import Definitions.hex_97.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LogSingularValuesEuclidNormCartanPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.Dec
end GlobalTheory.Dec


