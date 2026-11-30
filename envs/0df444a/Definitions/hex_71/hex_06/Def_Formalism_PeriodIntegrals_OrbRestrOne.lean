-- Prove2me | Definitions.hex_71.hex_06.Def_Formalism_PeriodIntegrals_OrbRestrOne
-- name    : Formalism_PeriodIntegrals_OrbRestrOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:35.323399+00:00
-- url     : https://prove2.me/theorems/710660cd-667e-48a2-a326-ce70a9b1943d
-- title:
--   Orb Restr One
-- statement:
--   Definitions and structural lemmas for Orb Restr One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbRestrOne.lean

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace PI.OrbJet
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
variable {D : D7}
def OrbitRestrictionAtConjugate (E : Ent D) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p), nP D p = 1 → ∀ (u : D.what₂.Word) (i : ℕ),
    ∀ Th, ThetaExpansionRealPlaces D p Th → ∀ z, (oneLoc E p h5 u i z (restr1 D p z Th)).AdmB
end PI.OrbJet
end


