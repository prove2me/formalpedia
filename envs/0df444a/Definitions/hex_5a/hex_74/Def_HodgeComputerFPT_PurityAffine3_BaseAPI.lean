-- Prove2me | Definitions.hex_5a.hex_74.Def_HodgeComputerFPT_PurityAffine3_BaseAPI
-- name    : HodgeComputerFPT_PurityAffine3_BaseAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:38:30.709153+00:00
-- url     : https://prove2.me/theorems/5a745187-f55d-5402-aed8-2621a31ef059
-- title:
--   HodgeComputer definitions: PurityAffine3 BaseAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityAffine3_BaseAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityAffine3.lean

import Definitions.hex_ae.hex_43.Def_HodgeComputerFPT_PurityAffine3_EngineAPI
import Theorems.hex_01.hex_28.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_bridges

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u

lemma permReg_poly3_y0_y1 {K : Type u} [Field K] {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0)
    {b₀ : Poly2 K} (hb₀ : b₀.Monic) :
    IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀] :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_bridges.{u}).permReg_poly3_y0_y1 ha₀ hb₀

lemma permReg_poly3_y0_y1_y2 {K : Type u} [Field K] {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0)
    {b₀ : Poly2 K} (hb₀ : b₀.Monic) {H₃ : Poly3 K} (hH₃ : H₃.Monic) :
    IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, H₃] :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_bridges.{u}).permReg_poly3_y0_y1_y2 ha₀ hb₀ hH₃

lemma permReg_poly3_poly2_poly3 {K : Type u} [Field K] {p : Poly2 K} (hp : p ≠ 0)
    {Q : Poly3 K} {B : Poly2 K} (hB : B ≠ 0) (hQlc : Q.leadingCoeff = B) :
    IsPermRegular (Localization.Away (Polynomial.C B))
      (fun i => awayMap (Polynomial.C B) (![Polynomial.C p, Q] i)) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_bridges.{u}).permReg_poly3_poly2_poly3 hp hB hQlc

theorem EtalePoly3Data.vanish_y0_y1 {K : Type u} [Field K] [CharZero K]
    {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {b₀ : Poly2 K} (hb₀ : b₀.Monic)
    (ha' : IsUnit (E.φ (Polynomial.C (Polynomial.C a₀.derivative))))
    (hb' : IsUnit (E.φ (Polynomial.C b₀.derivative))) :
    SpecSupportVanishes K R ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b₀)] 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_bridges.{u}).EtalePoly3Data_vanish_y0_y1 E ha₀ hb₀ ha' hb'

theorem EtalePoly3Data.vanish_y0_y2 {K : Type u} [Field K] [CharZero K]
    {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {P : Poly3 K} {B : Poly2 K}
    (hB : B ≠ 0) (hPlc : P.leadingCoeff = B)
    (hBu : IsUnit (E.φ (Polynomial.C B)))
    (ha' : IsUnit (E.φ (Polynomial.C (Polynomial.C a₀.derivative))))
    (hP' : IsUnit (E.φ P.derivative)) :
    SpecSupportVanishes K R ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ P] 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_bridges.{u}).EtalePoly3Data_vanish_y0_y2 E ha₀ hB hPlc hBu ha' hP'

theorem EtalePoly3Data.vanish_y1_y2 {K : Type u} [Field K] [CharZero K]
    {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {P₁ : Poly2 K} (hP₁ : P₁ ≠ 0) {Q₁ : Poly3 K} {B : Poly2 K}
    (hB : B ≠ 0) (hQlc : Q₁.leadingCoeff = B)
    (hBu : IsUnit (E.φ (Polynomial.C B)))
    (hP₁' : IsUnit (E.φ (Polynomial.C P₁.derivative)))
    (hQ₁' : IsUnit (E.φ Q₁.derivative)) :
    SpecSupportVanishes K R ![E.φ (Polynomial.C P₁), E.φ Q₁] 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_bridges.{u}).EtalePoly3Data_vanish_y1_y2 E hP₁ hB hQlc hBu hP₁' hQ₁'

theorem EtalePoly3Data.vanish_y0_y1_y2 {K : Type u} [Field K] [CharZero K]
    {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {b₀ : Poly2 K} (hb₀ : b₀.Monic)
    {H₃ : Poly3 K} (hH₃ : H₃.Monic)
    (ha' : IsUnit (E.φ (Polynomial.C (Polynomial.C a₀.derivative))))
    (hb' : IsUnit (E.φ (Polynomial.C b₀.derivative)))
    (hH' : IsUnit (E.φ H₃.derivative)) :
    SpecSupportVanishes K R
      ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b₀), E.φ H₃] 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_bridges.{u}).EtalePoly3Data_vanish_y0_y1_y2 E ha₀ hb₀ hH₃ ha' hb' hH'

lemma one_mem_sup_span_mul {R : Type u} [CommRing R] (I : Ideal R) {x y : R}
    (hx : (1 : R) ∈ I ⊔ Ideal.span {x}) (hy : (1 : R) ∈ I ⊔ Ideal.span {y}) :
    (1 : R) ∈ I ⊔ Ideal.span {x * y} :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_bridges.{u}).one_mem_sup_span_mul I hx hy

end FptCech


