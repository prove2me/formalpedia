-- Prove2me | Definitions.hex_f2.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicNormBoundedStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicNormBoundedStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:29:38.230217+00:00
-- url     : https://prove2.me/theorems/f2c25d7b-65d8-5f77-afc7-d5cffeb52b0e
-- title:
--   Compact Adelic Norm Bounded Statement
-- statement:
--   Definitions and structural lemmas for Compact Adelic Norm Bounded Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactAdelicNormBoundedStatement.lean

import Mathlib
import Definitions.hex_5c.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicNormBounded
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal


