-- Prove2me | Definitions.hex_75.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalWittIsotropicToE0Statement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalWittIsotropicToE0Statement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:22:56.161603+00:00
-- url     : https://prove2.me/theorems/755235ae-c0df-5342-8727-8eb1ab68e66e
-- title:
--   Local Witt Isotropic To E0 Statement
-- statement:
--   Definitions and structural lemmas for Local Witt Isotropic To E0 Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalWittIsotropicToE0Statement.lean

import Mathlib
import Definitions.hex_47.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalWittIsotropicToE0
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage


