-- Prove2me | Definitions.hex_82.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_EmbExists
-- name    : Formalism_LocalToGlobal_Divisibility_JetBounds_EmbExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:34:59.675806+00:00
-- url     : https://prove2.me/theorems/821c0482-f7b5-5294-82a3-6e18c6c2b592
-- title:
--   Emb Exists
-- statement:
--   Definitions and structural lemmas for Emb Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/EmbExists.lean

import Definitions.hex_87.hex_a7.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_IsExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
def EmbExists : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (w : HeightOneSpectrum (𝓞 K)) (l : ℕ) [Fact l.Prime],
    plc w = l → ∃ ι : K →+* ℂ_[l], EmbAt w l ι
def EmbForces : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (w : HeightOneSpectrum (𝓞 K)) (l : ℕ) [Fact l.Prime]
    (ι : K →+* ℂ_[l]), EmbAt w l ι → plc w = l
end Formalism.L2.DIV


