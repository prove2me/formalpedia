-- Prove2me | Definitions.hex_3a.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TransportMon
-- name    : Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TransportMon
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T05:44:22.747676+00:00
-- url     : https://prove2.me/theorems/3aab056e-ef74-50b4-bdb6-9bea19ac4fa9
-- title:
--   Transport Mon
-- statement:
--   Definitions and structural lemmas for Transport Mon, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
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
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
def LowDiv (mo : TV n' (m + 1) →₀ ℕ) : Prop :=
  (∀ x (a : Fin r), lowP Fr p x ∣ mo (plVar Fr hk nL x a)) ∧ ∀ x (b : Fin K), lowP Fr p x ∣ mo (noVar Fr hk nL x b)
def GeoOK : Prop :=
  ∀ (j : ℕ), j < Fr.J → ∀ y ∈ Fr.letters (j : ℤ), ∀ x' : TL J nL r,
    posOf n' (posTL Fr x') = posOf n' y → lowP Fr p x' ∣ p ^ Fr.dist (j : ℤ) y
def LD {R : Type*} [CommSemiring R] (P : MvPolynomial (TV n' (m + 1)) R) : Prop :=
  ∀ mo ∈ P.support, LowDiv Fr p hk nL mo
end Formalism.MainNotions.TestSideWords


