-- Prove2me | Definitions.hex_72.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientVanishing
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientVanishing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T11:05:46.905864+00:00
-- url     : https://prove2.me/theorems/720f1f10-5df5-5c08-9c56-9b0a3540c693
-- title:
--   Quotient Vanishing
-- statement:
--   Definitions and structural lemmas for Quotient Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuotientVanishing.lean

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_38.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBasisDiagonalTwistedCentralizerStatement
import Definitions.hex_22.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjCompactOfDiagonalNilradicalStatement
import Definitions.hex_98.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnfoldWeightedAverageStatement
import Definitions.hex_a7.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalTranslationMeasurePreservingStatement
import Definitions.hex_a7.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjTwistedCentralizerStatement
import Definitions.hex_1e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightNilradicalIntegralOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
namespace GlobalTheory.CompanionTheory.LocVan
end GlobalTheory.CompanionTheory.LocVan
end


