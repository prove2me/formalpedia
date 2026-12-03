-- Prove2me | Definitions.hex_56.hex_e2.Def_HodgeComputerFPT_PurityAffine3API
-- name    : HodgeComputerFPT_PurityAffine3API
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:44:53.116262+00:00
-- url     : https://prove2.me/theorems/56e2388e-926f-5c19-98ea-91763b190fba
-- title:
--   HodgeComputer definitions: PurityAffine3API
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityAffine3API` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityAffine3.lean

import Definitions.hex_5a.hex_74.Def_HodgeComputerFPT_PurityAffine3_BaseAPI
import Theorems.hex_5a.hex_a7.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_level0
import Theorems.hex_88.hex_7f.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_level1
import Theorems.hex_2a.hex_0e.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_level2b

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u

theorem specSupportVanishes_etale3_level0 {K : Type u} [Field K] [CharZero K]
    {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀)
    {b₀ : Poly2 K} (hb₀ : b₀.map (Ideal.Quotient.mk (Ideal.span {a₀})) ≠ 0)
    {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (E.φ (Polynomial.C b₀)) (E.φ ∘ fs))) 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level0.{u}).specSupportVanishes_etale3_level0 E ha₀_mon ha₀_irr hb₀ fs

theorem specSupportVanishes_etale3_level1 {K : Type u} [Field K] [CharZero K]
    {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {m : ℕ} (fs : Fin m → Poly3 K)
    (hndvd : ∀ r : Poly1 K, Irreducible r → r ∣ a₀ →
      ∃ i : Fin m, ¬(Polynomial.C (Polynomial.C r) ∣ fs i)) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a₀))) (E.φ ∘ fs)) 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level1.{u}).specSupportVanishes_etale3_level1 E ha₀ fs hndvd

theorem specSupportVanishes_etale3 {K : Type u} [Field K] [CharZero K]
    {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {f g : Poly3 K} (hfg : IsRelPrime f g) :
    SpecSupportVanishes K R ![E.φ f, E.φ g] 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level2b.{u}).specSupportVanishes_etale3 E hfg

theorem specSupportVanishes_etale3_mv {K : Type u} [Field K] [CharZero K]
    {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {f g : MvPolynomial (Fin 3) K} (hfg : IsRelPrime f g) :
    SpecSupportVanishes K R ![E.φ (mvPoly3Equiv K f), E.φ (mvPoly3Equiv K g)] 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level2b.{u}).specSupportVanishes_etale3_mv E hfg

end FptCech


