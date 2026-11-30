-- Prove2me | Definitions.hex_da.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLevelOn
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLevelOn
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T22:38:31.816854+00:00
-- url     : https://prove2.me/theorems/da7eded3-2203-4b6d-ac0d-3af00ce50951
-- title:
--   Is Level On
-- statement:
--   Definitions and structural lemmas for Is Level On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLevelOn.lean

import Mathlib
import Definitions.hex_17.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegRel
import Definitions.hex_f8.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Rosati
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
def IsLevelOn {Y : Scheme.{0}} {s : Y ⟶ Sp R} (o₀ : Pre b s) {G : Over Y} [GrpObj G] {g : ℕ}
    (f : (Fin g ⊕ Fin g → ℤ) →ₗ[ℤ] D.La) (n d L : ℕ) (lev : (Fin g ⊕ Fin g → ℤ) → (𝟙_ (Over Y) ⟶ G))
    (χ : o₀.A ⟶ G) (ψ : D.La → (𝟙_ (Over Y) ⟶ G)) (T : Over Y) (lv : D.La → (T ⟶ o₀.A)) : Prop :=
  (∀ x y, lv (x + y) = lv x * lv y) ∧ (∀ (c : D.O) x, lv (c • x) = lv x ≫ o₀.act.act c) ∧
    (∀ x, lv (L • x) = 1) ∧ (∀ a, toUnit T ≫ lev a = (lv (f a) ^ d) ≫ χ) ∧
    (∀ y, (lv y ^ (d * n)) ≫ χ = toUnit T ≫ ψ y) ∧
    ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (x : Sp κ ⟶ T.left) (β : R →+* κ), x ≫ T.hom ≫ s = spMap β →
      ∃ I : TateIsoO D κ (Over.mk (x ≫ T.hom) ⟶ o₀.A) (fun c g' => g' ≫ o₀.act.act c)
          (fun m g₁ g₂ z => Out.WeilIs o₀.A (o₀.P.pull (lift (𝟙 o₀.A) (𝟙 o₀.A)).left) m g₁ g₂ (unitOn z)),
        ∀ y, (Over.homMk x rfl : Over.mk (x ≫ T.hom) ⟶ T) ≫ lv y = I.ev L y
end GlobalTheory.UPel.HT


