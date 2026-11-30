-- Prove2me | Definitions.hex_17.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegRel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegRel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T22:36:45.231611+00:00
-- url     : https://prove2.me/theorems/172947b8-79c0-4b75-96f7-8eee5f88ed7e
-- title:
--   Sieg Rel
-- statement:
--   Definitions and structural lemmas for Sieg Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegRel.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R}
def SiegRel {g n L : ℕ} {B : Type} [CommRing B] {ζ : B} {S : Scheme.{0}} {s : S ⟶ Sp R} {sc : S ⟶ Sp B}
    (f : (Fin g ⊕ Fin g → ℤ) →ₗ[ℤ] D.La) (k d : ℕ) (o : Obj b L s) (c : SiegPre g n ζ sc) : Prop :=
  ∃ (χ : o.A ⟶ c.A) (χ' : c.A ⟶ o.A), IsMonHom χ ∧ IsMonHom χ' ∧ χ ≫ χ' = (𝟙 o.A) ^ k ∧
    χ' ≫ χ = (𝟙 c.A) ^ k ∧ LBIso (c.P.pull (χ ⊗ₘ χ).left) (lbPow o.P k) ∧
    (∀ a, c.lev a = (o.eta (f a) ^ d) ≫ χ) ∧
    ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ S) (y : D.La),
      toUnit (Over.mk x) ≫ ((o.eta y ^ (d * n)) ≫ χ) = 1 ↔ ∃ a, y = f a
end GlobalTheory.UPel.HT


