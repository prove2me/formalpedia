-- Prove2me | Definitions.hex_bd.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStepNilExp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStepNilExp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:58:45.771721+00:00
-- url     : https://prove2.me/theorems/bdbdb392-a988-4fae-a4ec-2e403bf888ce
-- title:
--   Exists Is Step Nil Exp
-- statement:
--   Definitions and structural lemmas for Exists Is Step Nil Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsStepNilExp.lean

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SqLift.DPStep
variable {R : Type} [CommRing R] {I : Ideal R}
def prods (κ : DividedPowers I) (m : ℕ) : Set R :=
  {x | ∃ l : List (ℕ × R), (∀ p ∈ l, p.2 ∈ I) ∧ m ≤ (l.map Prod.fst).sum ∧
    x = (l.map fun p ↦ κ.dpow p.1 p.2).prod}
end GlobalTheory.SqLift.DPStep
namespace GlobalTheory.SqLift.DPStep
variable {R : Type} [CommRing R] {I : Ideal R}
def idl (κ : DividedPowers I) (m : ℕ) : Ideal R := Ideal.span (prods κ m)
end GlobalTheory.SqLift.DPStep


