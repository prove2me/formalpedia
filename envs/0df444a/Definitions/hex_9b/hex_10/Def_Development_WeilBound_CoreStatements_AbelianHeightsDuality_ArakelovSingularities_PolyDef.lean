-- Prove2me | Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:26:03.812062+00:00
-- url     : https://prove2.me/theorems/9b1066dd-9b74-56d6-a223-55e5df30627e
-- title:
--   Poly Def
-- statement:
--   Definitions and structural lemmas for Poly Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyDef.lean

import Mathlib
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.Amb
variable {k : Type} [CommRing k]
def PolyCovered {X : Scheme.{0}} (f : X ⟶ Sp k) (d : ℕ) : Prop :=
  ∃ ξ : X, (∀ y : Sp k, f ξ ⤳ y) ∧ ∀ x : X, ∃ (σ : Type) (_ : Fintype σ) (e : Sp (MvPolynomial σ k) ⟶ X), IsOpenImmersion e ∧
    Fintype.card σ = d ∧ e ≫ f = spMap (MvPolynomial.C : k →+* MvPolynomial σ k) ∧
    x ∈ Set.range e ∧ ξ ∈ Set.range e
end GlobalTheory.Amb


