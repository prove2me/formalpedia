-- Prove2me | Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T22:43:28.168074+00:00
-- url     : https://prove2.me/theorems/8727e000-993a-59ff-acf0-4a50c503b175
-- title:
--   Is GPull
-- statement:
--   Definitions and structural lemmas for Is GPull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsGPull.lean

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT.Gen
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R R' : Type} [CommRing R] [CommRing R'] [Algebra ℚ R']
  {S S' : Scheme.{0}}
def IsGPull {b : Base D R} {gb : GBase D.toG R'} {N : ℕ} {s' : S' ⟶ Sp R'} {s : S ⟶ Sp R}
    (o' : GObj gb N s') (o : Obj b N s) (f : S' ⟶ S) : Prop :=
  ∃ (φA : o'.A.left ⟶ o.A.left) (φ₂ : (G2 o'.A).left ⟶ (G2 o.A).left),
    IsGrpPullback o'.A o.A f φA ∧ IsSquare φA φ₂ ∧
    (∀ c : D.O, (o'.act.act c).left ≫ φA = φA ≫ (o.act.act c).left) ∧ Nonempty (LBIso o'.P (o.P.pull φ₂)) ∧
    ∀ y : D.La, (o'.eta y).left ≫ φA = f ≫ (o.eta y).left
end GlobalTheory.UPel.HT.Gen


