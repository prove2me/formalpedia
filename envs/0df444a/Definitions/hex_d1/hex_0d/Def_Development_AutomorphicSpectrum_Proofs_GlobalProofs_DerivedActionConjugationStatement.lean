-- Prove2me | Definitions.hex_d1.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionConjugationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionConjugationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:57:40.182564+00:00
-- url     : https://prove2.me/theorems/d10dc184-3b42-55da-b1ef-71336b570286
-- title:
--   Derived Action Conjugation Statement
-- statement:
--   Definitions and structural lemmas for Derived Action Conjugation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionConjugationStatement.lean

import Mathlib
import Definitions.hex_98.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionConjugation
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


