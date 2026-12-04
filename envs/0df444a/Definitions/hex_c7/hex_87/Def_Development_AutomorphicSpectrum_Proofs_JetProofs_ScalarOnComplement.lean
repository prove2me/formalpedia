-- Prove2me | Definitions.hex_c7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_ScalarOnComplement
-- name    : Development_AutomorphicSpectrum_Proofs_JetProofs_ScalarOnComplement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:20:18.37912+00:00
-- url     : https://prove2.me/theorems/c787f8dc-1653-523a-92d6-c739125b04d2
-- title:
--   Scalar On Complement
-- statement:
--   Definitions and structural lemmas for Scalar On Complement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/ScalarOnComplement.lean

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_MulExpOfMulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCSS GlobalTheory.CompanionTheory.HCSide
open scoped InnerProductSpace
namespace GlobalTheory.CompanionTheory.HCSide.CentreNone
variable {n a : ℕ} {ε : Fin n → Bool}
end GlobalTheory.CompanionTheory.HCSide.CentreNone
end


