-- Prove2me | Definitions.hex_2f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodFunctionLineDerivativeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodFunctionLineDerivativeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:49:26.283044+00:00
-- url     : https://prove2.me/theorems/2f4afcff-67b4-5941-a0a8-47febb60d7cd
-- title:
--   Good Function Line Derivative Statement
-- statement:
--   Definitions and structural lemmas for Good Function Line Derivative Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GoodFunctionLineDerivativeStatement.lean

import Mathlib
import Definitions.hex_e1.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodFunctionLineDerivative
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Topology


