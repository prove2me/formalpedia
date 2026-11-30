-- Prove2me | Definitions.hex_a8.hex_b9.Def_Formalism_PeriodIntegrals_OrbAddOne
-- name    : Formalism_PeriodIntegrals_OrbAddOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:54.429251+00:00
-- url     : https://prove2.me/theorems/a8b96c77-c263-40e7-9055-1abc4f965c11
-- title:
--   Orb Add One
-- statement:
--   Definitions and structural lemmas for Orb Add One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbAddOne.lean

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
def OrbitsAddAtConjugate (E : Ent D) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p), nP D p = 1 → ∀ (u : D.what₂.Word) (i : ℕ), i < D.R.m →
    ∀ β : Pl D → ℝ, (∀ z, OneGe E p h5 u i z (β z)) →
    ∀ Th, ThetaExpansionRealPlaces D p Th → OJ.KvalGe (D.R.N i) (D.R.N (i + 1)) p (E.nu u i) Th (∑ z, β z)
end PI.OrbJet
end


