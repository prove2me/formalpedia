-- Prove2me | Definitions.hex_be.hex_55.Def_HodgeComputerFormal_CechDeRham_Support1API
-- name    : HodgeComputerFormal_CechDeRham_Support1API
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:12:58.164917+00:00
-- url     : https://prove2.me/theorems/be55058c-d2ed-5519-ab44-72bcfd55072f
-- title:
--   HodgeComputer definitions: CechDeRham Support1API
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_Support1API` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Support.lean

import Definitions.hex_6b.hex_e0.Def_HodgeComputerFormal_CechDeRham_Support1
import Theorems.hex_8a.hex_a9.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_support_homAlg

set_option autoImplicit false

noncomputable section

namespace HodgeComputer.CechDeRham

universe u v

namespace KComplex

variable {K : Type u} [CommRing K]

theorem kerToFib_isQuasiIso {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (hsurj : ∀ n, Function.Surjective (φ.f n)) : (kerToFib φ).IsQuasiIso :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_homAlg.kerToFib_isQuasiIso φ hsurj

theorem fibComp_exact_at_mid {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ) (z : (fib (g.comp f)).H n) :
    (fibCompMap f g).mapH n z = 0 ↔
      ∃ w : (fib f).H n, (fibCompIncl f g).mapH n w = z :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_homAlg.fibComp_exact_at_mid f g n z

theorem fibComp_exact_at_right {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ) (z : (fib g).H n) :
    fibCompConnecting f g n z = 0 ↔
      ∃ w : (fib (g.comp f)).H n, (fibCompMap f g).mapH n w = z :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_homAlg.fibComp_exact_at_right f g n z

theorem fibComp_exact_at_left {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ) (z : (fib f).H (n + 1)) :
    (fibCompIncl f g).mapH (n + 1) z = 0 ↔
      ∃ w : (fib g).H n, fibCompConnecting f g n w = z :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_homAlg.fibComp_exact_at_left f g n z

theorem fibComp_five_lemma {A₁ B₁ C₁ A₂ B₂ C₂ : KComplex.{u, v} K}
    {f₁ : KChainMap A₁ B₁} {g₁ : KChainMap B₁ C₁}
    {f₂ : KChainMap A₂ B₂} {g₂ : KChainMap B₂ C₂}
    (pA : KChainMap A₁ A₂) (pB : KChainMap B₁ B₂) (pC : KChainMap C₁ C₂)
    (hsqf : f₂.comp pA = pB.comp f₁) (hsqg : g₂.comp pB = pC.comp g₁)
    (hsqgf : (g₂.comp f₂).comp pA = pC.comp (g₁.comp f₁))
    (hf : (fibMap pA pB hsqf).IsQuasiIso) (hg : (fibMap pB pC hsqg).IsQuasiIso) :
    (fibMap pA pC hsqgf).IsQuasiIso :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_homAlg.fibComp_five_lemma pA pB pC hsqf hsqg hsqgf hf hg

lemma fibCompMap_bijective_of_fib_vanish {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (h0 : Subsingleton ((fib f).H n)) (h1 : Subsingleton ((fib f).H (n + 1))) :
    Function.Bijective ((fibCompMap f g).mapH n) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_homAlg.fibCompMap_bijective_of_fib_vanish f g n h0 h1

lemma fib_vanish_of_comp_and_right {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (hcomp : Subsingleton ((fib (g.comp f)).H n))
    (hright : Subsingleton ((fib g).H (n - 1))) :
    Subsingleton ((fib f).H n) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_homAlg.fib_vanish_of_comp_and_right f g n hcomp hright

lemma mapH_bijective_of_fib_vanish {A B : KComplex.{u, v} K}
    (f : KChainMap A B) (n : ℤ)
    (h0 : Subsingleton ((fib f).H n)) (h1 : Subsingleton ((fib f).H (n + 1))) :
    Function.Bijective (f.mapH n) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_homAlg.mapH_bijective_of_fib_vanish f n h0 h1

end KComplex

end HodgeComputer.CechDeRham


