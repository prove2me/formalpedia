-- Prove2me | Definitions.hex_8e.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteKTypeDecompositionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteKTypeDecompositionStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T20:20:48.331811+00:00
-- url     : https://prove2.me/theorems/8e81913a-daf9-50bf-9e3c-59a58a2565c8
-- title:
--   Finite KType Decomposition Statement
-- statement:
--   Definitions and structural lemmas for Finite KType Decomposition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteKTypeDecompositionStatement.lean

import Mathlib
import Definitions.hex_b7.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteKTypeDecomposition
import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis GlobalTheory.CompanionTheory.SiegelFrame


