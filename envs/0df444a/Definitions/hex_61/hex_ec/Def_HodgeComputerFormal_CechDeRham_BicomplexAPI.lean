-- Prove2me | Definitions.hex_61.hex_ec.Def_HodgeComputerFormal_CechDeRham_BicomplexAPI
-- name    : HodgeComputerFormal_CechDeRham_BicomplexAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:57:59.411451+00:00
-- url     : https://prove2.me/theorems/61ecdad9-cd77-52af-84b6-ac5c31fdd928
-- title:
--   HodgeComputer definitions: CechDeRham BicomplexAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_BicomplexAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Bicomplex.lean

import Definitions.hex_08.hex_6a.Def_HodgeComputerFormal_CechDeRham_Bicomplex
import Theorems.hex_52.hex_95.Thm_HodgeComputer_Formal_CechDeRham_bicomplex_theorems

set_option autoImplicit false

universe u v

namespace HodgeComputer.CechDeRham

namespace KBicomplex

variable {K : Type u} [CommRing K]

lemma totTransposeMap_isQuasiIso (B : KBicomplex.{u, v} K) :
    B.totTransposeMap.IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.bicomplex_theorems.{u, v}.totTransposeMap_isQuasiIso B

theorem augToTot_isQuasiIso (B : KBicomplex.{u, v} K)
    (A : ℕ → Type v) [∀ p, AddCommGroup (A p)] [∀ p, Module K (A p)]
    (dA : ∀ p, A p →ₗ[K] A (p + 1)) (hdA : ∀ p, (dA (p + 1)).comp (dA p) = 0)
    (ε : ∀ p, A p →ₗ[K] B.obj p 0)
    (hεH : ∀ p, (B.dH p 0).comp (ε p) = (ε (p + 1)).comp (dA p))
    (hεV : ∀ p, (B.dV p 0).comp (ε p) = 0)
    (hεInj : ∀ p, Function.Injective (ε p))
    (hV0 : ∀ p (y : B.obj p 0), B.dV p 0 y = 0 → ∃ a : A p, ε p a = y)
    (hVexact : ∀ p q (y : B.obj p (q + 1)), B.dV p (q + 1) y = 0 →
      ∃ z : B.obj p q, B.dV p q z = y) :
    (augToTot B A dA hdA ε hεH hεV).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.bicomplex_theorems.{u, v}.augToTot_isQuasiIso B A dA hdA ε hεH hεV hεInj hV0 hVexact

theorem augRowToTot_isQuasiIso (B : KBicomplex.{u, v} K)
    (A : ℕ → Type v) [∀ q, AddCommGroup (A q)] [∀ q, Module K (A q)]
    (dA : ∀ q, A q →ₗ[K] A (q + 1)) (hdA : ∀ q, (dA (q + 1)).comp (dA q) = 0)
    (ε : ∀ q, A q →ₗ[K] B.obj 0 q)
    (hεV : ∀ q, (B.dV 0 q).comp (ε q) = (ε (q + 1)).comp (dA q))
    (hεH : ∀ q, (B.dH 0 q).comp (ε q) = 0)
    (hεInj : ∀ q, Function.Injective (ε q))
    (hH0 : ∀ q (y : B.obj 0 q), B.dH 0 q y = 0 → ∃ a : A q, ε q a = y)
    (hHexact : ∀ p q (y : B.obj (p + 1) q), B.dH (p + 1) q y = 0 →
      ∃ z : B.obj p q, B.dH p q z = y) :
    (augRowToTot B A dA hdA ε hεV hεH).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.bicomplex_theorems.{u, v}.augRowToTot_isQuasiIso B A dA hdA ε hεV hεH hεInj hH0 hHexact

end KBicomplex

namespace KComplex

variable {K : Type u} [CommRing K]

theorem fib_exact_at_fib {A B : KComplex.{u, v} K} (φ : KChainMap A B) (n : ℤ)
    (z : (fib φ).H n) :
    (fibProj φ).mapH n z = 0 ↔ ∃ b : B.H (n - 1), fibConnecting φ n b = z :=
  HodgeComputer.Formal.CechDeRham.bicomplex_theorems.{u, v}.fib_exact_at_fib φ n z

theorem fib_exact_at_A {A B : KComplex.{u, v} K} (φ : KChainMap A B) (n : ℤ)
    (a : A.H n) :
    φ.mapH n a = 0 ↔ ∃ z : (fib φ).H n, (fibProj φ).mapH n z = a :=
  HodgeComputer.Formal.CechDeRham.bicomplex_theorems.{u, v}.fib_exact_at_A φ n a

theorem fib_exact_at_B {A B : KComplex.{u, v} K} (φ : KChainMap A B) (n : ℤ)
    (b : B.H (n - 1)) :
    fibConnecting φ n b = 0 ↔ ∃ a : A.H (n - 1), φ.mapH (n - 1) a = b :=
  HodgeComputer.Formal.CechDeRham.bicomplex_theorems.{u, v}.fib_exact_at_B φ n b

theorem fibMap_isQuasiIso {A₁ B₁ A₂ B₂ : KComplex.{u, v} K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂}
    (fA : KChainMap A₁ A₂) (fB : KChainMap B₁ B₂) (hsq : φ₂.comp fA = fB.comp φ₁)
    (hfA : fA.IsQuasiIso) (hfB : fB.IsQuasiIso) :
    (fibMap fA fB hsq).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.bicomplex_theorems.{u, v}.fibMap_isQuasiIso fA fB hsq hfA hfB

lemma fibCompMap_surjective_of_fib_vanish {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (h1 : Subsingleton ((fib f).H (n + 1))) :
    Function.Surjective ((fibCompMap f g).mapH n) :=
  HodgeComputer.Formal.CechDeRham.bicomplex_theorems.{u, v}.fibCompMap_surjective_of_fib_vanish f g n h1

lemma fib_comp_vanish_of_vanish {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (hf : Subsingleton ((fib f).H n)) (hg : Subsingleton ((fib g).H n)) :
    Subsingleton ((fib (g.comp f)).H n) :=
  HodgeComputer.Formal.CechDeRham.bicomplex_theorems.{u, v}.fib_comp_vanish_of_vanish f g n hf hg

end KComplex

end HodgeComputer.CechDeRham


