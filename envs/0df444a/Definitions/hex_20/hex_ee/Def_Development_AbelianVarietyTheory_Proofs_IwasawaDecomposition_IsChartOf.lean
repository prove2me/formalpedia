-- Prove2me | Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T17:29:51.903171+00:00
-- url     : https://prove2.me/theorems/20eebea1-14fe-5f0a-b431-6d8fc78c0c69
-- title:
--   Is Chart Of
-- statement:
--   Definitions and structural lemmas for Is Chart Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsChartOf.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.TorRef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l}
def IsChartOf (Z : GMod Xo c) {R : Type} [CommRing R] {ω : R →+* c.F} (C : Model Xo c ω) (a : 𝓞 c.F)
    (b : 𝓞 c.F →+* R) (u : C.X ⟶ Z.X) : Prop :=
  IsOpenImmersion u ∧ u ≫ Z.s = C.s ≫ spMap b ∧
    Set.range u = Z.s ⁻¹' {x : Sp (𝓞 c.F) | a ∉ x.asIdeal} ∧ C.j ≫ u = Z.j ∧ Nonempty (SABMap C.t Z.t u)
end GlobalTheory.TorRef


