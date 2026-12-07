-- Prove2me | Definitions.hex_08.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitarySendsIsotropicStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitarySendsIsotropicStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:37:17.19235+00:00
-- url     : https://prove2.me/theorems/0841f64f-aced-47e1-b4ef-7cebbc9cfd30
-- title:
--   Rational Unitary Sends Isotropic Statement
-- statement:
--   Definitions and structural lemmas for Rational Unitary Sends Isotropic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalUnitarySendsIsotropicStatement.lean

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitarySendsIsotropic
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


