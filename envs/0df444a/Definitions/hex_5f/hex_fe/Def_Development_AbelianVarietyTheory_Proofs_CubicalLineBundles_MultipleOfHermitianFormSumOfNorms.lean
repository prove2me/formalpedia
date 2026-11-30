-- Prove2me | Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultipleOfHermitianFormSumOfNorms
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultipleOfHermitianFormSumOfNorms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T02:27:08.744745+00:00
-- url     : https://prove2.me/theorems/5ffe8873-726a-5d08-b22f-eb840e54605b
-- title:
--   Multiple Of Hermitian Form Sum Of Norms
-- statement:
--   Definitions and structural lemmas for Multiple Of Hermitian Form Sum Of Norms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/MultipleOfHermitianFormSumOfNorms.lean

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeForm
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
namespace GlobalTheory.CM.HermSq
section general
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (br : R →+* R)
def IsSumOfNorms (B : M → M → R) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (l : J → M →ₗ[R] R), ∀ x y, B x y = ∑ k, l k x * br (l k y)
variable {br}
variable (g : M → M →ₗ[R] R) (herm : ∀ x y, g x y = br (g y x))
variable (pos : ∀ x, x ≠ 0 → ∃ q : ℕ, 1 ≤ q ∧ g x x = q)
end general
end GlobalTheory.CM.HermSq


