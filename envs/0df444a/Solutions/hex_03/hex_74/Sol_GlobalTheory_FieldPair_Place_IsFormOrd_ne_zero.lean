-- Prove2me | solution 1 for GlobalTheory.FieldPair.Place.IsFormOrd.ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:06:08.553876+00:00
-- url     : https://prove2.me/submissions/c319f201-56bc-4194-a9eb-e9b89fedc1eb

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Theorems.hex_ab.hex_1e.Thm_GlobalTheory_FieldPair_Place_toRat_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
attribute [instance] Place.dvr
open GlobalTheory.FieldPair.Place
variable {c : k →+* K} (E : Place c) {n : ℕ}
variable {E}
namespace GlobalTheory.FieldPair.Place
namespace IsFormOrd
theorem _root_.solution {η : Forms c n} {a : ℤ} (h : E.IsFormOrd η a) : η ≠ 0 := by
  obtain ⟨ω, hω, f, rfl, -⟩ := h
  exact smul_ne_zero f.ne_zero (E.toRat_ne_zero hω)
end IsFormOrd
end GlobalTheory.FieldPair.Place
