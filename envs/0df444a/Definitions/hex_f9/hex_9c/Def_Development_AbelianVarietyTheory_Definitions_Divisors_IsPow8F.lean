-- Prove2me | Definitions.hex_f9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPow8F
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsPow8F
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:30:37.604209+00:00
-- url     : https://prove2.me/theorems/f99ccf55-806c-5edf-88ed-4caa313aa413
-- title:
--   Is Pow8 F
-- statement:
--   Definitions and structural lemmas for Is Pow8 F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsPow8F.lean

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.MBLow
def IsPow8 {S : Scheme.{0}} (P P₈ : PolAV S) (d : ℕ) (pr : Fin 8 → (P₈.A ⟶ P.A)) (inc : P.A ⟶ P₈.A) : Prop :=
  (∀ u, IsMonHom (pr u)) ∧ IsMonHom inc ∧ (∀ (T : Over S) (y : Fin 8 → (T ⟶ P.A)), ∃! x : T ⟶ P₈.A, ∀ u, x ≫ pr u = y u) ∧
    (∀ u, inc ≫ pr u = if u = 0 then 𝟙 P.A else 1) ∧ LBIso (P₈.L.pull inc.left) (lbPow P.L d)
def IsPow8F {K : Type} [Field K] [NumberField K] (F F₈ : SemiFib K) (d : ℕ) (e : Fin 8 × Fin F.P₀.g ≃ Fin F₈.P₀.g) : Prop :=
  ∃ (pr : Fin 8 → (F₈.P₀.A ⟶ F.P₀.A)) (inc : F.P₀.A ⟶ F₈.P₀.A) (prG : Fin 8 → (F₈.G ⟶ F.G)),
    IsPow8 F.P₀ F₈.P₀ d pr inc ∧ (∀ u, IsMonHom (prG u)) ∧
    (∀ (T : Over (Sp (𝓞 K))) (y : Fin 8 → (T ⟶ F.G)), ∃! x : T ⟶ F₈.G, ∀ u, x ≫ prG u = y u) ∧
    (∀ u, F₈.φ ≫ (prG u).left = (pr u).left ≫ F.φ) ∧
    ∀ u i u', F₈.v (e (u, i)) ≫ pr u' = if u = u' then F.v i else toUnit _ ≫ η[F.P₀.A]
end GlobalTheory.MBLow
end


