-- Prove2me | Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugationInvariantValuationFieldStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugationInvariantValuationFieldStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:33:59.930661+00:00
-- url     : https://prove2.me/theorems/d553f8ce-6338-5f4f-bf6b-f1e8ed86cd7e
-- title:
--   Conjugation Invariant Valuation Field Statement
-- statement:
--   Definitions and structural lemmas for Conjugation Invariant Valuation Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjugationInvariantValuationFieldStatement.lean

import Mathlib
import Definitions.hex_cd.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugationInvariantValuationField
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal


