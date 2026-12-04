-- Prove2me | Definitions.hex_51.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFibreMeasureUnramifiedFormulaStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFibreMeasureUnramifiedFormulaStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:05:38.763494+00:00
-- url     : https://prove2.me/theorems/51db4bfd-03e2-506f-b32e-bf83bae5ea57
-- title:
--   Local Fibre Measure Unramified Formula Statement
-- statement:
--   Definitions and structural lemmas for Local Fibre Measure Unramified Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFibreMeasureUnramifiedFormulaStatement.lean

import Mathlib
import Definitions.hex_4f.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFibreMeasureUnramifiedFormula
import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory


