-- Prove2me | Definitions.hex_6c.hex_2d.Def_Formalism_PeriodIntegrals_OrbAddUp
-- name    : Formalism_PeriodIntegrals_OrbAddUp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:19.542683+00:00
-- url     : https://prove2.me/theorems/6c2d74b6-a1a4-4892-8d08-99fbc18ed21d
-- title:
--   Orb Add Up
-- statement:
--   Definitions and structural lemmas for Orb Add Up, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbAddUp.lean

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
def OrbitsAddLowerBound (E : Ent D) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (h : OrbOK D p) (u : D.what₂.Word) (i : ℕ), i < D.R.m → ∀ R : Finset (Pl D), IsReps D p R →
    ∀ (ep : ℂ_[p]) (sg : Pl D → ℂ_[p]) (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p]), BeOK D p R ep sg be →
    ∀ β : Pl D → ℝ, (∀ r ∈ R, OrbGe E p h u i r ep (sg r) (be r) (β r)) →
    ∀ Th, ThetaExpansionAllPlaces D p R ep sg be Th → OJ.KvalGe (D.R.N i) (D.R.N (i + 1)) p (E.nu u i) Th (∑ r ∈ R, β r)
end PI.OrbJet
end


