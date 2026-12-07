-- Prove2me | Definitions.hex_cc.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLeviMinimalOfCommutesProjectionsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLeviMinimalOfCommutesProjectionsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:29:35.272881+00:00
-- url     : https://prove2.me/theorems/cc557ab6-6ab6-5715-98e2-66cc6110fa77
-- title:
--   Mem Levi Minimal Of Commutes Projections Statement
-- statement:
--   Definitions and structural lemmas for Mem Levi Minimal Of Commutes Projections Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemLeviMinimalOfCommutesProjectionsStatement.lean

import Mathlib
import Definitions.hex_41.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLeviMinimalOfCommutesProjections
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


