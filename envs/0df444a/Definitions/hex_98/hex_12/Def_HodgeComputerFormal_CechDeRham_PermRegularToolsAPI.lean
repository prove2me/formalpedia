-- Prove2me | Definitions.hex_98.hex_12.Def_HodgeComputerFormal_CechDeRham_PermRegularToolsAPI
-- name    : HodgeComputerFormal_CechDeRham_PermRegularToolsAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:05:18.494702+00:00
-- url     : https://prove2.me/theorems/9812b892-b374-5aba-8a24-d9f58d4ea0b9
-- title:
--   HodgeComputer definitions: CechDeRham PermRegularToolsAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PermRegularToolsAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PermRegularTools.lean

import Definitions.hex_31.hex_1f.Def_HodgeComputerFormal_CechDeRham_PermRegularTools
import Theorems.hex_d5.hex_87.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_permRegularTools

set_option autoImplicit false

noncomputable section

open scoped Polynomial

namespace HodgeComputer.CechDeRham

universe u v

theorem IsPermRegular.ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    {c : ℕ} {t : Fin c → A} (ht : IsPermRegular A t) :
    IsPermRegular B (e ∘ t) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegularTools.{u, 0}).ringEquiv e ht

theorem IsPermRegular.map_of_basis {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {ι : Type v} (b : Module.Basis ι A B) {c : ℕ} {t : Fin c → A} (ht : IsPermRegular A t) :
    IsPermRegular B (algebraMap A B ∘ t) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegularTools.{u, v}).map_of_basis b ht

theorem IsPermRegular.localization {A : Type u} [CommRing A] (M : Submonoid A)
    (B : Type u) [CommRing B] [Algebra A B] [IsLocalization M B]
    {c : ℕ} {t : Fin c → A} (ht : IsPermRegular A t) :
    IsPermRegular B (algebraMap A B ∘ t) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegularTools.{u, 0}).localization M B ht

theorem IsPermRegular.of_isRegular {A : Type u} [CommRing A] {a : A} (ha : IsRegular a) :
    IsPermRegular A ![a] :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegularTools.{u, 0}).of_isRegular ha

theorem IsPermRegular.of_ne_zero {A : Type u} [CommRing A] [IsDomain A] {a : A} (ha : a ≠ 0) :
    IsPermRegular A ![a] :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegularTools.{u, 0}).of_ne_zero ha

lemma mem_ideal_map_C_iff {A : Type u} [CommRing A] (I : Ideal A) (q : A[X]) :
    q ∈ Ideal.map Polynomial.C I ↔ ∀ n : ℕ, q.coeff n ∈ I :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegularTools.{u, 0}).mem_ideal_map_C_iff I q

lemma mem_ideal_map_C_iff_map_eq_zero {A : Type u} [CommRing A] (I : Ideal A) (q : A[X]) :
    q ∈ Ideal.map Polynomial.C I ↔ q.map (Ideal.Quotient.mk I) = 0 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegularTools.{u, 0}).mem_ideal_map_C_iff_map_eq_zero I q

lemma mem_span_sup_map_C_iff_dvd {A : Type u} [CommRing A] (I : Ideal A) (p q : A[X]) :
    q ∈ Ideal.span {p} ⊔ Ideal.map Polynomial.C I ↔
      p.map (Ideal.Quotient.mk I) ∣ q.map (Ideal.Quotient.mk I) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegularTools.{u, 0}).mem_span_sup_map_C_iff_dvd I p q

theorem IsPermRegular.snoc_monic {A : Type u} [CommRing A] {c : ℕ} {t : Fin c → A}
    (ht : IsPermRegular A t) {p : A[X]} (hp : p.Monic) :
    IsPermRegular A[X] (Fin.snoc (fun i => Polynomial.C (t i)) p) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegularTools.{u, 0}).snoc_monic ht hp

theorem IsPermRegular.snoc_cube {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {c : ℕ} {t : Fin c → A} {h : A} (ht : IsPermRegular A (Fin.snoc t h))
    {u : R} (hu : u ^ 3 = -(algebraMap A R h))
    (b : Module.Basis (Fin 3) A R) (hb : ∀ k : Fin 3, b k = ![1, u, u ^ 2] k) :
    IsPermRegular R (Fin.snoc (fun i => algebraMap A R (t i)) u) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegularTools.{u, 0}).snoc_cube ht hu b hb

theorem IsPermRegular.of_coprime_mul {A : Type u} [CommRing A] [IsDomain A]
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ∀ x y : A, a * x = b * y → b ∣ x) :
    IsPermRegular A ![a, b] :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegularTools.{u, 0}).of_coprime_mul ha hb hab

theorem IsPermRegular.of_isRelPrime {A : Type u} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsRelPrime a b) :
    IsPermRegular A ![a, b] :=
  (HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegularTools.{u, 0}).of_isRelPrime ha hb hab

end HodgeComputer.CechDeRham


