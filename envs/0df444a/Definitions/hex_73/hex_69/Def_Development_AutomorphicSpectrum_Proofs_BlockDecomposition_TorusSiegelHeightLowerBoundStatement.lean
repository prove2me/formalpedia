-- Prove2me | Definitions.hex_73.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusSiegelHeightLowerBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusSiegelHeightLowerBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:36:58.151639+00:00
-- url     : https://prove2.me/theorems/73693ab9-d853-5288-95ca-0301d0d6a1d8
-- title:
--   Torus Siegel Height Lower Bound Statement
-- statement:
--   Definitions and structural lemmas for Torus Siegel Height Lower Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusSiegelHeightLowerBoundStatement.lean

import Mathlib
import Definitions.hex_d4.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusSiegelHeightLowerBound
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal


