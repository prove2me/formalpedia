-- Prove2me | Definitions.hex_06.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusConjugateUnipotentBoundedStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusConjugateUnipotentBoundedStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T18:59:15.699209+00:00
-- url     : https://prove2.me/theorems/06c653fb-f500-5f2e-9af7-97834acfedf0
-- title:
--   Torus Conjugate Unipotent Bounded Statement
-- statement:
--   Definitions and structural lemmas for Torus Conjugate Unipotent Bounded Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusConjugateUnipotentBoundedStatement.lean

import Mathlib
import Definitions.hex_23.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusConjugateUnipotentBounded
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


