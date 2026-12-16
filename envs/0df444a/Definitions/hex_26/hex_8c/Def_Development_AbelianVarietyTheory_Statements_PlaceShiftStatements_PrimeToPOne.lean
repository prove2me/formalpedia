-- Prove2me | Definitions.hex_26.hex_8c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PrimeToPOne
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PrimeToPOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:16:21.241975+00:00
-- url     : https://prove2.me/theorems/268c376a-5505-58e3-982e-92e61e32049a
-- title:
--   Prime To POne
-- statement:
--   Definitions and structural lemmas for Prime To POne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/PrimeToPOne.lean

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix
open IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct Classical ComplexOrder
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LKCx
def PrimeToP {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {k : Type} [Field k]
    {β : R →+* k} {N : ℕ} (o : Obj b N (spMap β)) (π : End0 (av o)) : Prop :=
  ∃ (m d : ℕ) (ψ ψ' : End (av o)), m.Coprime p ∧ d.Coprime p ∧ (m : ℤ) • π = toEnd0 _ ψ ∧
    ψ ≫ ψ' = d • 𝟙 _ ∧ ψ' ≫ ψ = d • 𝟙 _
def FixBridgeC : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] (b : Base D R)
    (β : R →+* ℂ) (N N' : ℕ), 3 ≤ N → N ∣ N' → N'.Coprime p → ∀ (g : G.GAf),
    (∀ k ∈ L.KN N', g * k * g⁻¹ ∈ L.KN N) →
    ∀ (M : Model b N) (M' : Model b N') (q₁ q₂ : M'.X ⟶ M.X), IsHecke L β M' M q₁ 1 → IsHecke L β M' M q₂ g →
    ∀ (y : Sp ℂ ⟶ M'.X) (o : Obj b N' (spMap β)), Classifies M' y o →
      (y ≫ q₂ = y ≫ q₁ ↔ ∃ π ga, PrimeToP o π ∧ IsGamma L o π ga⁻¹ ∧ ga * g⁻¹ ∈ L.KN N) ∧
      ∀ (π : End0 (av o)) ga (π' : End0 (av o)) ga', PrimeToP o π → IsGamma L o π ga⁻¹ → ga * g⁻¹ ∈ L.KN N → PrimeToP o π' → IsGamma L o π' ga'⁻¹ → ga' * g⁻¹ ∈ L.KN N → π = π'
end GlobalTheory.LKCx


