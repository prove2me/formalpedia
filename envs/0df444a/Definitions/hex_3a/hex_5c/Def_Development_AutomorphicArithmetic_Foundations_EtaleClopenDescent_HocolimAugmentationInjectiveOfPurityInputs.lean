-- Prove2me | Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:52.124018+00:00
-- url     : https://prove2.me/theorems/3a5c6c6d-555c-40c7-b90d-95c1baab1deb
-- title:
--   Hocolim Augmentation Injective Of Purity Inputs
-- statement:
--   Definitions and structural lemmas for Hocolim Augmentation Injective Of Purity Inputs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
namespace UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
abbrev Sx (E : Spc) (n : ℕ) (T : Scheme.{0}ᵒᵖ) : Type := (E.obj (op (SimplexCategory.mk n))).obj T
def gen (E : Spc) (n : ℕ) (T : Scheme.{0}ᵒᵖ) (s : Sx E n T) : ((((chainsP R).obj E).X n).obj T) :=
  Finsupp.single (ULift.up s) 1
section Elt
variable {J : Type} [Preorder J] (Z : J ⥤ PSh)
abbrev ch {n : ℕ} {T : Scheme.{0}ᵒᵖ} (x : Sx (hoc Z) n T) : Fin (n+1) ⥤ (Z.flip.obj T).Elements :=
  chn (n := op (SimplexCategory.mk n)) x
instance {T : Scheme.{0}ᵒᵖ} : Quiver.IsThin (Z.flip.obj T).Elements := fun a b => by
  change Subsingleton {f : a.1 ⟶ b.1 // _}
  infer_instance
def cone {n : ℕ} {T : Scheme.{0}ᵒᵖ} (x : Sx (hoc Z) n T) (e : (Z.flip.obj T).Elements)
    (φ : e ⟶ (ch Z x).obj 0) : Sx (hoc Z) (n+1) T :=
  ComposableArrows.precomp (n := n) (ch Z x) φ
def pt {T : Scheme.{0}ᵒᵖ} (e : (Z.flip.obj T).Elements) : Sx (hoc Z) 0 T :=
  ComposableArrows.mk₀ e
def under {n : ℕ} {T : Scheme.{0}ᵒᵖ} (x : Sx (hoc Z) (n+1) T) (e : (Z.flip.obj T).Elements)
    (φ : e ⟶ (ch Z x).obj 0) (i : Fin (n+2)) : e ⟶ (ch Z (((hoc Z).δ i).app T x)).obj 0 :=
  φ ≫ (ch Z x).map (homOfLE (Fin.zero_le _))
end Elt
section Abs
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W)
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)
abbrev rs {n : ℕ} (s : Sx (hoc Z) n T) : Sx (hoc Z) n W := ((hoc Z).obj (op (SimplexCategory.mk n))).map f s
def Good {n : ℕ} (s : Sx (hoc Z) n T) : Prop := Nonempty (e (π n s) ⟶ (ch Z (rs Z f s)).obj 0)
open Classical in

def L (R : Type) [CommRing R] (n : ℕ) (s : Sx (hoc Z) n T) : (((chainsP R).obj (hoc Z)).X (n+1)).obj W :=
  if h : Good Z f π e s then gen (hoc Z) (n+1) W (cone Z (rs Z f s) (e (π n s)) h.some) else 0
def Lh (R : Type) [CommRing R] (n : ℕ) : (((chainsP R).obj (hoc Z)).X n).obj T →ₗ[ULift.{1} R] (((chainsP R).obj (hoc Z)).X (n+1)).obj W :=
  Finsupp.linearCombination (ULift.{1} R) (fun s : ULift (Sx (hoc Z) n T) => L Z f π e R n s.down)
end Abs
section Key
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W)
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)
end Key
section Lin
variable {R : Type} [CommRing R]
def Sup (E : Spc) (n : ℕ) (T : Scheme.{0}ᵒᵖ) (z : (((chainsP R).obj E).X n).obj T) (G : Set (Sx E n T)) : Prop :=
  ∀ u : ULift (Sx E n T), (show ULift (Sx E n T) →₀ ULift.{1} R from z) u ≠ 0 → u.down ∈ G
end Lin
section Bd
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W) {R : Type} [CommRing R]
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)
def Qh {P : PSh} (e : P.obj T → (Z.flip.obj W).Elements) :
    (((chainsP R).obj (disc.obj P)).X 0).obj T →ₗ[ULift.{1} R] (((chainsP R).obj (hoc Z)).X 0).obj W :=
  Finsupp.linearCombination (ULift.{1} R) (fun s : ULift (P.obj T) => gen (hoc Z) 0 W (pt Z (e s.down)))
abbrev pa {P : PSh} (a : hoc Z ⟶ disc.obj P) (T : Scheme.{0}ᵒᵖ) (n : ℕ) (s : Sx (hoc Z) n T) : P.obj T :=
  (a.app (op (SimplexCategory.mk n))).app T s
end Bd
section Geo
end Geo
end UpperTheory.Cb.ConeDifferentials


