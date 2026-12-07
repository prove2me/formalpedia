-- Prove2me | Definitions.hex_f5.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitaryWittExtensionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitaryWittExtensionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:11.908478+00:00
-- url     : https://prove2.me/theorems/f529f2de-ea1a-5033-bf93-4112ad3c3167
-- title:
--   Rational Unitary Witt Extension Statement
-- statement:
--   Definitions and structural lemmas for Rational Unitary Witt Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalUnitaryWittExtensionStatement.lean

import Mathlib
import Definitions.hex_e9.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitaryWittExtension
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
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


