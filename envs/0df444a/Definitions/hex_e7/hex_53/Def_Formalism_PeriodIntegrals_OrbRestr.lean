-- Prove2me | Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
-- name    : Formalism_PeriodIntegrals_OrbRestr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T03:45:49.82841+00:00
-- url     : https://prove2.me/theorems/e753a5ee-dc7c-482d-8b6c-c87dc7e938e6
-- title:
--   Orb Restr
-- statement:
--   Definitions and structural lemmas for Orb Restr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbRestr.lean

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
def OrbitRestriction (E : Ent D) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (h : OrbOK D p) (u : D.what₂.Word) (i : ℕ) (R : Finset (Pl D)), IsReps D p R →
    ∀ (ep : ℂ_[p]) (sg : Pl D → ℂ_[p]) (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p]), BeOK D p R ep sg be →
    ∀ Th, ThetaExpansionAllPlaces D p R ep sg be Th → ∀ r ∈ R, OrbitThetaExpansion (orbLoc E p h u i r (restr D p r Th)) ep (sg r) (be r)
end PI.OrbJet
end


