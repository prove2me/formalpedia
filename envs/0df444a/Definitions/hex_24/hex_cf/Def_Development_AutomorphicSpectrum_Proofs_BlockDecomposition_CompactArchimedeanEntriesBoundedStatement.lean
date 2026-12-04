-- Prove2me | Definitions.hex_24.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactArchimedeanEntriesBoundedStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactArchimedeanEntriesBoundedStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T19:20:27.829493+00:00
-- url     : https://prove2.me/theorems/24cfe0d8-4adf-572a-824d-cd58e260fcc9
-- title:
--   Compact Archimedean Entries Bounded Statement
-- statement:
--   Definitions and structural lemmas for Compact Archimedean Entries Bounded Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactArchimedeanEntriesBoundedStatement.lean

import Mathlib
import Definitions.hex_4c.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactArchimedeanEntriesBounded
import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal


