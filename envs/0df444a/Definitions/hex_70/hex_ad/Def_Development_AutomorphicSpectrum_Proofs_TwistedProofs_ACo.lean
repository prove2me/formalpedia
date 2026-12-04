-- Prove2me | Definitions.hex_70.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ACo
-- name    : Development_AutomorphicSpectrum_Proofs_TwistedProofs_ACo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:03:55.882219+00:00
-- url     : https://prove2.me/theorems/70ad92d4-4269-5eaa-bf93-c3bf3dcf29f1
-- title:
--   ACo
-- statement:
--   Definitions and structural lemmas for ACo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/ACo.lean

import Mathlib
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ipf.Val.SphM
def aCo (q c t k j : ℕ) : ℂ :=
  (q : ℂ) ^ ((c - j) * (k - j)) * (Formalism.L2.Col.gaussBin q t (k - j) : ℂ) * (((Real.sqrt q : ℝ) : ℂ) ^ c)⁻¹ ^ k *
    (((Real.sqrt q : ℝ) : ℂ) ^ (c + t)) ^ j
end GlobalTheory.CompanionTheory.Ipf.Val.SphM
end


