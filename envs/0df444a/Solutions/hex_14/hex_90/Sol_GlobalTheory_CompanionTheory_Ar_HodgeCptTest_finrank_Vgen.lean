-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeCptTest.finrank_Vgen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:16:31.669513+00:00
-- url     : https://prove2.me/submissions/fce6befb-2bb1-4ef5-b491-40fb11d38611

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_de.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ImaginaryRootConj
import Theorems.hex_ba.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_HodgeCptTest_V_isVB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeCptTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Y : Model Xo c β} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type}
  {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
namespace GlobalTheory.CompanionTheory.Ar.HodgeCptTest
theorem _root_.solution (s) : Module.finrank Ω (𝔐.Vgen s) = labelRk D s := by
  obtain ⟨U, hU, b, hb, hfr⟩ := V_isVB 𝔐 s ⟨genPt 𝔐.ξ, specializes_rfl⟩ trivial
  rw [← hb, finrank_span_eq_card (hfr _ trivial hU).1, Fintype.card_fin]
end GlobalTheory.CompanionTheory.Ar.HodgeCptTest
