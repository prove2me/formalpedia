-- Prove2me | Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PoincareDualityProjectivePoint
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PoincareDualityProjectivePoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:23:37.790716+00:00
-- url     : https://prove2.me/theorems/cbc38491-161e-5bb6-9bdf-339f459ecf92
-- title:
--   Poincare Duality Projective Point
-- statement:
--   Definitions and structural lemmas for Poincare Duality Projective Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/PoincareDualityProjectivePoint.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace GlobalTheory.EtC
def PoincareDualityProjectivePoint : Prop := ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{0}}
  [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k)), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsProjOver p →
  ∀ (d : ℕ) [SmoothOfRelativeDimension d p],
  ∃ (x : Spec (CommRingCat.of k) ⟶ X) (η : Ht q (sch.obj X) (2 * d) d), x ≫ p = 𝟙 _ ∧
    (∀ V : X.Opens, (V : Set X) = (Set.range x)ᶜ → pull _ (sch.map V.ι) _ _ η = 0) ∧
    (∀ t : Ht q (sch.obj X) (2 * d) d, ∃ c : ℕ, t = c • η) ∧
    (addOrderOf η = q → ∀ (n i : ℤ) (a : Ht q (sch.obj X) n i), a ≠ 0 →
      ∃ b : Ht q (sch.obj X) (2 * d - n) (d - i), cup q a b ≠ 0)
def PointClassOrder : Prop := ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{0}}
  [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k)), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsProjOver p →
  ∀ (d : ℕ) [SmoothOfRelativeDimension d p] (x : Spec (CommRingCat.of k) ⟶ X) (η : Ht q (sch.obj X) (2 * d) d),
    x ≫ p = 𝟙 _ → (∀ V : X.Opens, (V : Set X) = (Set.range x)ᶜ → pull _ (sch.map V.ι) _ _ η = 0) →
    (∀ t : Ht q (sch.obj X) (2 * d) d, ∃ c : ℕ, t = c • η) → addOrderOf η = q
def PoincareDualityProjective : Prop := ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{0}}
  [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k)), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsProjOver p →
  ∀ (d : ℕ) [SmoothOfRelativeDimension d p],
  ∃ tr : Ht q (sch.obj X) (2 * d) d ≃+ ZMod q, ∀ (n i : ℤ) (φ : Ht q (sch.obj X) (2 * d - n) (d - i) →+ ZMod q),
    ∃! a : Ht q (sch.obj X) n i, ∀ b, φ b = tr ((cup q a b).cast (by ring) (by ring))
end GlobalTheory.EtC
end


