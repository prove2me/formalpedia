-- Prove2me | Definitions.hex_74.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeRelationOfPullbackIsoThickening
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeRelationOfPullbackIsoThickening
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:31:07.12881+00:00
-- url     : https://prove2.me/theorems/74cfe184-70d5-5a37-9454-303fa1a76e2a
-- title:
--   Multiplicative Relation Of Pullback Iso Thickening
-- statement:
--   Definitions and structural lemmas for Multiplicative Relation Of Pullback Iso Thickening, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicativeRelationOfPullbackIsoThickening.lean

import Definitions.hex_47.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThickId
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Obs GlobalTheory.LBLift
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LBLift.IsoRel
section Rel
variable {X X₀ Y Y₀ : Scheme.{0}}
abbrev Quad (i : X₀ ⟶ X) (L : LB X₀) (φ₀ φ₁ φ₂ : Y ⟶ X) : Type :=
  {p : Y.affineOpens × Small i L × Small i L × Small i L //
    p.1.1 ≤ φ₀ ⁻¹ᵁ p.2.1.1.1.1 ∧ p.1.1 ≤ φ₁ ⁻¹ᵁ p.2.2.1.1.1.1 ∧ p.1.1 ≤ φ₂ ⁻¹ᵁ p.2.2.2.1.1.1}
variable {i : X₀ ⟶ X} {L : LB X₀} {φ₀ φ₁ φ₂ : Y ⟶ X}
theorem Quad.le_W {p q : Quad i L φ₀ φ₁ φ₂} (h : p ≤ q) : p.1.1 ≤ q.1.1 :=
  (Prod.le_def.1 (Subtype.coe_le_coe.2 h)).1
theorem Quad.le_K₀ {p q : Quad i L φ₀ φ₁ φ₂} (h : p ≤ q) : p.1.2.1 ≤ q.1.2.1 :=
  (Prod.le_def.1 (Prod.le_def.1 (Subtype.coe_le_coe.2 h)).2).1
theorem Quad.le_K₁ {p q : Quad i L φ₀ φ₁ φ₂} (h : p ≤ q) : p.1.2.2.1 ≤ q.1.2.2.1 :=
  (Prod.le_def.1 (Prod.le_def.1 (Prod.le_def.1 (Subtype.coe_le_coe.2 h)).2).2).1
theorem Quad.le_K₂ {p q : Quad i L φ₀ φ₁ φ₂} (h : p ≤ q) : p.1.2.2.2 ≤ q.1.2.2.2 :=
  (Prod.le_def.1 (Prod.le_def.1 (Prod.le_def.1 (Subtype.coe_le_coe.2 h)).2).2).2
def quadW (i : X₀ ⟶ X) (L : LB X₀) (φ₀ φ₁ φ₂ : Y ⟶ X) : (Quad i L φ₀ φ₁ φ₂)ᵒᵖ ⥤ AffOp Y :=
  (Monotone.functor (f := fun p : Quad i L φ₀ φ₁ φ₂ ↦ p.1.1) fun _ _ h ↦ Quad.le_W h).op
def quadK₀ (i : X₀ ⟶ X) (L : LB X₀) (φ₀ φ₁ φ₂ : Y ⟶ X) : (Quad i L φ₀ φ₁ φ₂)ᵒᵖ ⥤ (Small i L)ᵒᵖ :=
  (Monotone.functor (f := fun p : Quad i L φ₀ φ₁ φ₂ ↦ p.1.2.1) fun _ _ h ↦ Quad.le_K₀ h).op
def quadK₁ (i : X₀ ⟶ X) (L : LB X₀) (φ₀ φ₁ φ₂ : Y ⟶ X) : (Quad i L φ₀ φ₁ φ₂)ᵒᵖ ⥤ (Small i L)ᵒᵖ :=
  (Monotone.functor (f := fun p : Quad i L φ₀ φ₁ φ₂ ↦ p.1.2.2.1) fun _ _ h ↦ Quad.le_K₁ h).op
def quadK₂ (i : X₀ ⟶ X) (L : LB X₀) (φ₀ φ₁ φ₂ : Y ⟶ X) : (Quad i L φ₀ φ₁ φ₂)ᵒᵖ ⥤ (Small i L)ᵒᵖ :=
  (Monotone.functor (f := fun p : Quad i L φ₀ φ₁ φ₂ ↦ p.1.2.2.2) fun _ _ h ↦ Quad.le_K₂ h).op
end Rel
section SlopeTestRemainingChoices
variable {X X₀ Y Y₀ : Scheme.{0}}
end SlopeTestRemainingChoices
end GlobalTheory.LBLift.IsoRel


