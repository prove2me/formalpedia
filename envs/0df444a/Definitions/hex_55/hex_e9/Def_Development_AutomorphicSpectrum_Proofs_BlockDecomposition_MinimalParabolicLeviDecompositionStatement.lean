-- Prove2me | Definitions.hex_55.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicLeviDecompositionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicLeviDecompositionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:32.704948+00:00
-- url     : https://prove2.me/theorems/55e9d0dc-1609-5bb5-8318-44445d3e5929
-- title:
--   Minimal Parabolic Levi Decomposition Statement
-- statement:
--   Definitions and structural lemmas for Minimal Parabolic Levi Decomposition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecompositionStatement.lean

import Mathlib
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicLeviDecomposition
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal


