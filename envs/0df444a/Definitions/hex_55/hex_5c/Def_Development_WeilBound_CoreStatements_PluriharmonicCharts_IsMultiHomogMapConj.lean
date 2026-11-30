-- Prove2me | Definitions.hex_55.hex_5c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMapConj
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMapConj
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:08:59.892179+00:00
-- url     : https://prove2.me/theorems/555c6704-f7f0-55d5-8d1a-0932bcb88f71
-- title:
--   Is Multi Homog Map Conj
-- statement:
--   Definitions and structural lemmas for Is Multi Homog Map Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsMultiHomogMapConj.lean

import Mathlib
import Definitions.hex_76.hex_d6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
namespace PositivityTheory.Xgp.c_bm_exists_boundary
open MvPolynomial Filter Topology
section Holo
variable {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
end Holo
section Forms
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
noncomputable def nd (a : K → ℕ) (z : (Σ k, J k) → ℂ) : ℝ := ∏ k, (∑ i, ‖z ⟨k, i⟩‖ ^ 2) ^ a k
end Forms
end PositivityTheory.Xgp.c_bm_exists_boundary


