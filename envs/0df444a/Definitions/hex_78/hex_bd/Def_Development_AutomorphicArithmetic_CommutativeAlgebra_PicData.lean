-- Prove2me | Definitions.hex_78.hex_bd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicData
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_PicData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:51:48.864999+00:00
-- url     : https://prove2.me/theorems/78bdf8d0-9434-49a8-ac60-4a91b8d18029
-- title:
--   Pic Data
-- statement:
--   Definitions and structural lemmas for Pic Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/PicData.lean

import Mathlib
import Definitions.hex_4f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueBaseChangeEqOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct
noncomputable section
namespace UpperTheory.PicD
section Rings
variable (A C : Type) [CommRing A] [CommRing C] [Algebra A C]
abbrev i1 : C →ₐ[A] C ⊗[A] C := Algebra.TensorProduct.includeLeft
abbrev i2 : C →ₐ[A] C ⊗[A] C := Algebra.TensorProduct.includeRight
abbrev c12 : C ⊗[A] C →ₐ[A] C ⊗[A] (C ⊗[A] C) :=
  Algebra.TensorProduct.map (AlgHom.id A C) (i1 A C)
abbrev c13 : C ⊗[A] C →ₐ[A] C ⊗[A] (C ⊗[A] C) :=
  Algebra.TensorProduct.map (AlgHom.id A C) (i2 A C)
abbrev c23 : C ⊗[A] C →ₐ[A] C ⊗[A] (C ⊗[A] C) := Algebra.TensorProduct.includeRight
variable {A C}
def theta (g : C ⊗[A] C) : C →ₗ[C] C ⊗[A] C := LinearMap.toSpanSingleton C _ g
abbrev Mg (g : C ⊗[A] C) : Submodule A C := GlobalTheory.FlatDescent.invariants (theta g)
end Rings
structure Data where
  S0 : CommRingCat.{0} ⥤ AddCommGrpCat.{1}
  S1 : CommRingCat.{0} ⥤ AddCommGrpCat.{1}
  d : S0 ⟶ S1
  ι : ∀ R : CommRingCat.{0}, Additive Rˣ →+ S0.obj R
  ι_nat : ∀ {R R' : CommRingCat.{0}} (f : R ⟶ R') (u : Rˣ),
    (S0.map f).hom (ι R (Additive.ofMul u)) = ι R' (Additive.ofMul (Units.map f.hom.toMonoidHom u))
  ι_inj : ∀ R, Function.Injective (ι R)
  d_eq_zero : ∀ (R : CommRingCat.{0}) (w : S0.obj R), (d.app R).hom w = 0 ↔ ∃ u, ι R u = w
  glue : ∀ (A C : Type) [CommRing A] [CommRing C] [Algebra A C] [Module.FaithfullyFlat A C] [Algebra.Etale A C]
    (w : S0.obj (CommRingCat.of C)),
    (S0.map (CommRingCat.ofHom (i1 A C).toRingHom)).hom w = (S0.map (CommRingCat.ofHom (i2 A C).toRingHom)).hom w →
    ∃ y : S0.obj (CommRingCat.of A), (S0.map (CommRingCat.ofHom (algebraMap A C))).hom y = w
  sep : ∀ (A C : Type) [CommRing A] [CommRing C] [Algebra A C] [Module.FaithfullyFlat A C] [Algebra.Etale A C],
    Function.Injective (S1.map (CommRingCat.ofHom (algebraMap A C))).hom
namespace Data
variable (P : Data)
def r0 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    P.S0.obj (CommRingCat.of R) →+ P.S0.obj (CommRingCat.of S) := (P.S0.map (CommRingCat.ofHom f)).hom
def r1 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    P.S1.obj (CommRingCat.of R) →+ P.S1.obj (CommRingCat.of S) := (P.S1.map (CommRingCat.ofHom f)).hom
def dd (R : Type) [CommRing R] : P.S0.obj (CommRingCat.of R) →+ P.S1.obj (CommRingCat.of R) :=
  (P.d.app (CommRingCat.of R)).hom
def un {R : Type} [CommRing R] (u : Rˣ) : P.S0.obj (CommRingCat.of R) :=
  P.ι (CommRingCat.of R) (Additive.ofMul u)
structure Triv {A : Type} [CommRing A] (z : P.S1.obj (CommRingCat.of A)) (M : Type) [AddCommGroup M] [Module A M]
    (C : Type) [CommRing C] [Algebra A C] (w : P.S0.obj (CommRingCat.of C)) (g : (C ⊗[A] C)ˣ) (t : M →ₗ[A] C) :
    Prop where
  dw : P.dd C w = P.r1 (algebraMap A C) z
  hg : P.un g = P.r0 (i2 A C).toRingHom w - P.r0 (i1 A C).toRingHom w
  ht : ∀ m, t m • (g : C ⊗[A] C) = (1 : C) ⊗ₜ[A] t m
  bij : Function.Bijective (LinearMap.liftBaseChange C t)
def Rel {A : Type} [CommRing A] (z : P.S1.obj (CommRingCat.of A)) (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C), Module.FaithfullyFlat A C ∧ Algebra.Etale A C ∧
    ∃ (w : P.S0.obj (CommRingCat.of C)) (g : (C ⊗[A] C)ˣ) (t : M →ₗ[A] C), P.Triv z M C w g t
def LocEx {A : Type} [CommRing A] (z : P.S1.obj (CommRingCat.of A)) : Prop :=
  ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C), Module.FaithfullyFlat A C ∧ Algebra.Etale A C ∧
    ∃ w : P.S0.obj (CommRingCat.of C), P.dd C w = P.r1 (algebraMap A C) z
end Data
end UpperTheory.PicD


