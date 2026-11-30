-- Prove2me | Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:48:18.295209+00:00
-- url     : https://prove2.me/theorems/d0a636df-c0ee-4e77-9d43-e896d61910d5
-- title:
--   Coeff Ev Pow One
-- statement:
--   Definitions and structural lemmas for Coeff Ev Pow One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoeffEvPowOne.lean

import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
section
variable {R : Type} [CommRing R] {σ : Type} [Finite σ]
def scl (w : σ → ℕ) (m : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => w s * m s
end
section
variable {R : Type} [CommRing R] {d : ℕ} (p : ℕ)
variable [hp : Fact p.Prime]
end
end PositivityTheory.HtPt.Cb


