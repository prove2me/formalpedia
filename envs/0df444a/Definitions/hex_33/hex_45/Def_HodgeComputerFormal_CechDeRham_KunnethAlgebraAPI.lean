-- Prove2me | Definitions.hex_33.hex_45.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraAPI
-- name    : HodgeComputerFormal_CechDeRham_KunnethAlgebraAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:17:51.200599+00:00
-- url     : https://prove2.me/theorems/3345c6cc-3b60-55e7-ac26-268d8f408b79
-- title:
--   KunnethAlgebraAPI: Thin Re-Exports of Algebraic & Affine Künneth Theorems
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_KunnethAlgebraAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethAlgebra.lean

import Definitions.hex_5c.hex_08.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebra1
import Definitions.hex_b2.hex_7e.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraFib
import Definitions.hex_1f.hex_34.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraField
import Definitions.hex_55.hex_f6.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraAffine
import Theorems.hex_42.hex_83.Thm_HodgeComputer_Formal_CechDeRham_kunnethAlgebra_homotopy
import Theorems.hex_ec.hex_ff.Thm_HodgeComputer_Formal_CechDeRham_kunnethAlgebra_tensorFib_qi
import Theorems.hex_8c.hex_bf.Thm_HodgeComputer_Formal_CechDeRham_kunnethAlgebra_field
import Theorems.hex_9a.hex_a1.Thm_HodgeComputer_Formal_CechDeRham_kunnethAlgebra_affine_qi

/-!
# KunnethAlgebraAPI: Thin Re-Exports of Algebraic & Affine Künneth Theorems
-/

set_option autoImplicit false

noncomputable section

open TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

theorem fibMap_isQuasiIso_left {K : Type u} [CommRing K] {A₁ B₁ A₂ B₂ : KComplex.{u, v} K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂}
    (fA : KChainMap A₁ A₂) (fB : KChainMap B₁ B₂) (hsq : φ₂.comp fA = fB.comp φ₁)
    (hFib : (KComplex.fibMap fA fB hsq).IsQuasiIso) (hfB : fB.IsQuasiIso) :
    fA.IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethAlgebra_homotopy.{u, v}.fibMap_isQuasiIso_left fA fB hsq hFib hfB

lemma tensorFibMap_isQuasiIso {K : Type u} [CommRing K] {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (hB : B.IsNatSupported) :
    (tensorFibMap (C := C) f hB).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethAlgebra_tensorFib_qi.{u, v} (C := C) f hB

theorem kunnethAlgMap_bijective {K : Type u} [Field K] (A B : KComplex.{u, v} K)
    (hA : A.IsNatSupported) (hB : B.IsNatSupported) (n : ℕ) :
    Function.Bijective (kunnethAlgMap A B hA hB n) :=
  HodgeComputer.Formal.CechDeRham.kunnethAlgebra_field.{u, v}.kunnethAlgMap_bijective A B hA hB n

/-- **Algebraic Künneth Isomorphism over a Field `K`:**
`(∀ p q, PLift (p + q = n) → H^p(A) ⊗_K H^q(B)) ≃ₗ[K] H^n(A ⊗_K B)`. -/
def kunnethAlgEquiv {K : Type u} [Field K] (A B : KComplex.{u, v} K)
    (hA : A.IsNatSupported) (hB : B.IsNatSupported) (n : ℕ) :
    (tensorBicomplex (cohomComplex A) (cohomComplex B)).totObj n ≃ₗ[K]
      (tensorComplex A B).H (Int.ofNat n) :=
  LinearEquiv.ofBijective (kunnethAlgMap A B hA hB n) (kunnethAlgMap_bijective A B hA hB n)

lemma kunnethAlgMap_natural {K : Type u} [Field K] {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (hA₁ : A₁.IsNatSupported) (hB₁ : B₁.IsNatSupported)
    (hA₂ : A₂.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    (φ : KChainMap A₁ A₂) (ψ : KChainMap B₁ B₂) (n : ℕ)
    (z : (tensorBicomplex (cohomComplex A₁) (cohomComplex B₁)).totObj n) :
    (tensorChainMap φ ψ).mapH (Int.ofNat n) (kunnethAlgMap A₁ B₁ hA₁ hB₁ n z) =
      kunnethAlgMap A₂ B₂ hA₂ hB₂ n
        (fun p q h => TensorProduct.map (φ.mapH (Int.ofNat p)) (ψ.mapH (Int.ofNat q)) (z p q h)) :=
  HodgeComputer.Formal.CechDeRham.kunnethAlgebra_field.{u, v}.kunnethAlgMap_natural hA₁ hB₁ hA₂ hB₂ φ ψ n z

theorem tensorChainMap_isQuasiIso {K : Type u} [Field K] {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (hA₁ : A₁.IsNatSupported) (hB₁ : B₁.IsNatSupported)
    (hA₂ : A₂.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    {φ : KChainMap A₁ A₂} {ψ : KChainMap B₁ B₂}
    (hφ : φ.IsQuasiIso) (hψ : ψ.IsQuasiIso) :
    (tensorChainMap φ ψ).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethAlgebra_field.{u, v}.tensorChainMap_isQuasiIso hA₁ hB₁ hA₂ hB₂ hφ hψ

theorem deRhamTensorMap_bijective (K : Type u) [CommRing K] {A B P : Type u}
    [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P)
    (hbij : Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)))
    (n : ℕ) :
    Function.Bijective (deRhamTensorMapFun K f g n) :=
  HodgeComputer.Formal.CechDeRham.kunnethAlgebra_affine_qi.{u}.deRhamTensorMap_bijective K f g hbij n

theorem deRhamTensorMap_isQuasiIso (K : Type u) [CommRing K] {A B P : Type u}
    [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P)
    (hbij : Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _))) :
    (deRhamTensorMap K f g).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethAlgebra_affine_qi.{u}.deRhamTensorMap_isQuasiIso K f g hbij

end HodgeComputer.CechDeRham


