-- Prove2me | Definitions.hex_d2.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_SymGSupport
-- name    : Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_SymGSupport
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T19:01:07.355236+00:00
-- url     : https://prove2.me/theorems/d2179a66-b70d-5b4b-bd0d-fe5d7a727057
-- title:
--   Sym GSupport
-- statement:
--   Definitions and structural lemmas for Sym GSupport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/SymGSupport.lean

import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Definitions.hex_3a.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TransportMon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.PlaneGramData Formalism.MainNotions.Pf14
variable {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K)
  {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
def RestGeo : Prop :=
  ∀ {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ → ∀ (p : ℕ) {J : ℕ} [NeZero J]
    (nL : ZMod J → ℕ), J = Fr.J → (∀ j, nL j = (Fr.LLset (segZ j)).card) → GeoOK Fr p nL
end Formalism.MainNotions.TestSideWords


