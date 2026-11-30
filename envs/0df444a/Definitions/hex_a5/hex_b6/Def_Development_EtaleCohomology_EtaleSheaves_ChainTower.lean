-- Prove2me | Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
-- name    : Development_EtaleCohomology_EtaleSheaves_ChainTower
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T21:07:16.568052+00:00
-- url     : https://prove2.me/theorems/a5b679ed-7e75-5d88-8ee8-5b919fac95b5
-- title:
--   Chain Tower
-- statement:
--   Definitions and structural lemmas for Chain Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
namespace LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
def Rl {A B : CochainComplex C ℤ} (φ : A ⟶ B) (M : CochainComplex C ℤ) (k m n : ℤ) : Prop :=
  ∀ (α : Cochain A M m) (β : Cochain B M n), δ n (n + 1) β = 0 → δ m n α = (Cochain.ofHom φ).comp β (zero_add n) →
    ∃ (a : Cochain A M k) (b : Cochain B M m), δ m n b = β ∧ δ k m a + (Cochain.ofHom φ).comp b (zero_add m) = α
def El {X Y : C} (g : X ⟶ Y) (M : CochainComplex C ℤ) (k m n : ℤ) : Prop :=
  ∀ (α : X ⟶ M.X m) (β : Y ⟶ M.X n), β ≫ M.d n (n + 1) = 0 → α ≫ M.d m n = g ≫ β →
    ∃ (a : X ⟶ M.X k) (b : Y ⟶ M.X m), b ≫ M.d m n = β ∧ a ≫ M.d k m + g ≫ b = α
def V {A M : CochainComplex C ℤ} {n : ℤ} (s : ℤ) (z : Cochain A M n) : Prop :=
  ∀ p q (h : p + n = q), s < p → z.v p q h = 0
def Rs {A B : CochainComplex C ℤ} (φ : A ⟶ B) (M : CochainComplex C ℤ) (k m n s : ℤ) : Prop :=
  ∀ (α : Cochain A M m) (β : Cochain B M n), V s α → V s β → δ n (n + 1) β = 0 →
    δ m n α = (Cochain.ofHom φ).comp β (zero_add n) →
    ∃ (a : Cochain A M k) (b : Cochain B M m), δ m n b = β ∧ δ k m a + (Cochain.ofHom φ).comp b (zero_add m) = α
end LateralTheory.E.ChainTower


