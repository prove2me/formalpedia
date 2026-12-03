-- Prove2me | Definitions.hex_c9.hex_8a.Def_HodgeComputerFPT_PurityThreefold_RamBaseAPI
-- name    : HodgeComputerFPT_PurityThreefold_RamBaseAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:52:54.35564+00:00
-- url     : https://prove2.me/theorems/c98a2263-1411-5f54-9c6a-a1d862470528
-- title:
--   HodgeComputer definitions: PurityThreefold RamBaseAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityThreefold_RamBaseAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityThreefold.lean

import Definitions.hex_d3.hex_d4.Def_HodgeComputerFPT_PurityThreefold_Ramified
import Theorems.hex_ce.hex_12.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityThreefold_ramBridges

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

lemma sqfree_gcd_split {F : Type u} [Field F] [CharZero F] {h : F[X]} (hh : h ≠ 0) (g : F[X]) :
    ∃ (d₁ q₁ : F[X]) (N : ℕ), d₁.Monic ∧ q₁.Monic ∧ IsCoprime d₁ q₁ ∧ IsCoprime q₁ g ∧
      d₁ ∣ g ∧ (d₁ * q₁) ∣ h ∧ h ∣ (d₁ * q₁) ^ N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramBridges.{u}).sqfree_gcd_split hh g

theorem IsPermRegular.of_three_pairs {A : Type u} [CommRing A] {a b c : A}
    (hab : IsPermRegular A ![a, b]) (hac : IsPermRegular A ![a, c])
    (hbc : IsPermRegular A ![b, c])
    (hc : ∀ z u v : A, c * z = u * a + v * b → ∃ w₁ w₂ : A, z = w₁ * a + w₂ * b) :
    IsPermRegular A ![a, b, c] :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramBridges.{u}).IsPermRegular_of_three_pairs hab hac hbc hc

lemma prime_C_of_irreducible {A : Type u} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {r : A} (hr : Irreducible r) : Prime (Polynomial.C r : A[X]) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramBridges.{u}).prime_C_of_irreducible hr

lemma isRelPrime_of_prime_not_dvd {A : Type u} [CommMonoidWithZero A] [IsCancelMulZero A]
    {p x : A} (hp : Prime p) (hndvd : ¬p ∣ x) : IsRelPrime p x :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramBridges.{u}).isRelPrime_of_prime_not_dvd hp hndvd

lemma irreducible_poly2_of_monic_map_irreducible {K K₁ : Type u} [Field K] [Field K₁]
    {b₀ : Poly2 K} (hb₀_mon : b₀.Monic) (π₁ : Poly1 K →+* K₁)
    (hb₀_irr : Irreducible (b₀.map π₁)) : Irreducible b₀ :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramBridges.{u}).irreducible_poly2_of_monic_map_irreducible hb₀_mon π₁ hb₀_irr

lemma lift_poly3_level0 {K K₂ : Type u} [Field K] [CommRing K₂]
    {a₀ : Poly1 K} {b₀ : Poly2 K}
    (π₂ : Poly2 K →+* K₂) (hπ₂_surj : Function.Surjective π₂)
    (hker₂ : RingHom.ker π₂ = Ideal.span {Polynomial.C a₀, b₀})
    {m : ℕ} (hs : Fin m → Poly3 K) (target : Poly3 K)
    (hmem : target.map π₂ ∈ Ideal.span (Set.range fun i => (hs i).map π₂)) :
    ∃ (W₁ W₂ : Poly3 K) (U : Fin m → Poly3 K),
      target = W₁ * Polynomial.C (Polynomial.C a₀) + W₂ * Polynomial.C b₀ + ∑ i : Fin m, U i * hs i :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramBridges.{u}).lift_poly3_level0 π₂ hπ₂_surj hker₂ hs target hmem

theorem RamifiedPoly3Data.vanish_y0_y1_u {K : Type u} [Field K] [CharZero K]
    {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) {a₀ : Poly1 K} {b₀ : Poly2 K}
    (hreg3 : IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, h])
    (ha₀' : IsUnit (D.φ (Polynomial.C (Polynomial.C a₀.derivative))))
    (hb₀' : IsUnit (D.φ (Polynomial.C b₀.derivative))) :
    SpecSupportVanishes K R
      ![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen] 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramBridges.{u}).vanish_y0_y1_u D hreg3 ha₀' hb₀'

theorem RamifiedPoly3Data.vanish_y0_u {K : Type u} [Field K] [CharZero K]
    {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) (hh : h ≠ 0)
    (hrel : IsRelPrime (Polynomial.C (Polynomial.C a₀)) h)
    (ha₀' : IsUnit (D.φ (Polynomial.C (Polynomial.C a₀.derivative)))) :
    SpecSupportVanishes K R ![D.φ (Polynomial.C (Polynomial.C a₀)), D.ψ CyclicAffine3.uGen] 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramBridges.{u}).vanish_y0_u D ha₀ hh hrel ha₀'

theorem RamifiedPoly3Data.vanish_y1_u {K : Type u} [Field K] [CharZero K]
    {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) {P : Poly2 K} (hP : P ≠ 0) (hh : h ≠ 0)
    (hrel : IsRelPrime (Polynomial.C P) h)
    (hP' : IsUnit (D.φ (Polynomial.C P.derivative))) :
    SpecSupportVanishes K R ![D.φ (Polynomial.C P), D.ψ CyclicAffine3.uGen] 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramBridges.{u}).vanish_y1_u D hP hh hrel hP'

end FptCech


