-- Prove2me | Definitions.hex_32.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionCommutatorStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionCommutatorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:27:25.012753+00:00
-- url     : https://prove2.me/theorems/328226db-72a4-543d-ad86-3013bb4168a5
-- title:
--   Derived Action Commutator Statement
-- statement:
--   Definitions and structural lemmas for Derived Action Commutator Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutatorStatement.lean

import Mathlib
import Definitions.hex_ee.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionCommutator
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff


