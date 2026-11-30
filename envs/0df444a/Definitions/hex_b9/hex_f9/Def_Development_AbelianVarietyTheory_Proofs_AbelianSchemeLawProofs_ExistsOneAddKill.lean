-- Prove2me | Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
-- name    : Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T08:00:02.731169+00:00
-- url     : https://prove2.me/theorems/b9f95f23-11bd-595a-86fd-f43ebd8d0544
-- title:
--   Exists One Add Kill
-- statement:
--   Definitions and structural lemmas for Exists One Add Kill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsOneAddKill.lean

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
namespace GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}
abbrev Fn (Z : Scheme.{0}) : Type := ∀ z : Z, Z.presheaf.stalk z
def Reg (V : Z.Opens) : Subring (Fn Z) where
  carrier := {F | ∃ a : Γ(Z, V), ∀ z (hz : z ∈ V), (Z.presheaf.germ V z hz).hom a = F z}
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, fun z hz => by rw [map_mul, ha, hb]; rfl⟩
  one_mem' := ⟨1, fun z hz => by rw [map_one]; rfl⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun z hz => by rw [map_add, ha, hb]; rfl⟩
  zero_mem' := ⟨0, fun z hz => by rw [map_zero]; rfl⟩
  neg_mem' := fun ⟨a, ha⟩ => ⟨-a, fun z hz => by rw [map_neg, ha]; rfl⟩
def IsLoc (D W : Z.Opens) (F : Fn Z) : Prop := ∀ z, z ∈ D ↔ z ∈ W ∧ IsUnit (F z)
def inv (F : Fn Z) : Fn Z := fun z => Ring.inverse (F z)
def Gen (D : Z.Opens) (S : Set (Fn Z)) : Prop :=
  ∀ F ∈ Reg D, ∃ b ∈ Subring.closure S, ∀ z ∈ D, F z = b z
def van (B : Subring (Fn Z)) (W : Z.Opens) : Ideal B where
  carrier := {b | ∀ z ∈ W, b.1 z = 0}
  add_mem' := fun {a b} ha hb z hz => by
    show a.1 z + b.1 z = 0
    rw [ha z hz, hb z hz, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c a ha z hz => by
    show c.1 z * a.1 z = 0
    rw [ha z hz, mul_zero]
def Sc {ι : Type} (U : ι → Z.Opens) (G : ι → Fn Z) (W : Z.Opens) (n : ℕ) (F : Fn Z) : Prop :=
  ∀ i, G i ^ n * F ∈ Reg (W ⊓ U i)
section Bundle
variable {ι : Type} {U : ι → Z.Opens} {G : ι → Fn Z}
variable (hU : ∀ z, ∃ i, z ∈ U i) (hG : ∀ i z, IsUnit (G i z))
include hU hG
end Bundle
end GlobalTheory.AmpleLocal


