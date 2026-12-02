-- Prove2me | Definitions.hex_02.hex_52.Def_HodgeComputerFPT_GlobalOneForm_BezoutianAPI
-- name    : HodgeComputerFPT_GlobalOneForm_BezoutianAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:58:06.227662+00:00
-- url     : https://prove2.me/theorems/0252a5f1-5bf0-5244-8b3f-7d6664c5b51c
-- title:
--   HodgeComputer definitions: GlobalOneForm BezoutianAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_BezoutianAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_57.hex_43.Def_HodgeComputerFPT_GlobalOneForm_Bezoutian
import Theorems.hex_79.hex_3c.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_bezoutian

set_option autoImplicit false

open scoped Polynomial BigOperators

namespace FptGlobalOneForm

theorem finiteDimensional_quot_of_monic_univar {F : Type*} [Field F] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) F)}
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic)
    (hmem : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) ∈ I) :
    FiniteDimensional F (MvPolynomial (Fin n) F ⧸ I) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_bezoutian.finiteDimensional_quot_of_monic_univar hp hmem

theorem schejaStorch_trace_mul_inv_eq {F : Type*} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    {Jinv : MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)}
    (hJinv : Jinv * Ideal.Quotient.mk (Ideal.span (Set.range f))
      (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det = 1)
    (x : MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) :
    Algebra.trace F (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) (x * Jinv) =
      schejaStorchEta hp U hU x :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_bezoutian.schejaStorch_trace_mul_inv_eq hp hpos U hU hJinv x

theorem schejaStorch_isReduced {F : Type*} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    (hJunit : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f))
      (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det)) :
    IsReduced (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_bezoutian.schejaStorch_isReduced hp hpos U hU hJunit

theorem schejaStorch_homog_socle_ne_zero {F : Type*} [Field F] {n N : ℕ} (hN : 1 ≤ N)
    {d : Fin n → ℕ} (hd : ∀ j, d j ≤ N) (hsum_ge : n ≤ ∑ j : Fin n, d j)
    {f : Fin n → MvPolynomial (Fin n) F}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hA : ∀ i : Fin n, (MvPolynomial.X i) ^ N = ∑ j : Fin n, A i j * f j)
    (hA_hom : ∀ i j : Fin n, (A i j).IsHomogeneous (N - d j))
    {Fsoc : MvPolynomial (Fin n) F} (hFhom : Fsoc.IsHomogeneous ((∑ j : Fin n, d j) - n))
    (hFnot : Fsoc ∉ Ideal.span (Set.range f)) :
    (Fsoc * A.det).coeff (Finsupp.equivFunOnFinite.symm fun _ => N - 1) ≠ 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_bezoutian.schejaStorch_homog_socle_ne_zero hN hd hsum_ge A hA hA_hom hFhom hFnot

theorem schejaStorchEta_indep {F : Type*} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p p' : Fin n → Polynomial F}
    (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    (hp' : ∀ i, (p' i).Monic) (hpos' : ∀ i, 0 < (p' i).natDegree)
    (U' : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU' : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p' i) = ∑ j : Fin n, U' i j * f j) :
    schejaStorchEta hp' U' hU' = schejaStorchEta hp U hU :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_bezoutian.schejaStorchEta_indep hp hpos U hU hp' hpos' U' hU'

theorem algRes_eq_schejaStorchEta {F : Type*} [Field F] {N : ℕ} (hN : 1 ≤ N)
    {f : Fin 4 → MvPolynomial (Fin 4) F}
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) F))
    (hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j)
    (g : MvPolynomial (Fin 4) F) :
    algRes N A g = schejaStorchEta (p := fun _ : Fin 4 => (Polynomial.X ^ N : Polynomial F))
      (fun _ => Polynomial.monic_X_pow N) A
      (fun i => by simp only [map_pow, Polynomial.aeval_X]; exact hA i)
      (Ideal.Quotient.mk (Ideal.span (Set.range f)) g) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_bezoutian.algRes_eq_schejaStorchEta hN A hA g

theorem algRes_gl_equiv {F : Type*} [Field F] (M : Matrix (Fin 4) (Fin 4) F) (hM : IsUnit M.det)
    {N N' : ℕ} (hN : 1 ≤ N) (hN' : 1 ≤ N')
    {f : Fin 4 → MvPolynomial (Fin 4) F}
    (A A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) F))
    (hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j)
    (hA' : ∀ i : Fin 4, (MvPolynomial.X i) ^ N' = ∑ j : Fin 4, A' i j * linChangeHom M (f j))
    (P : MvPolynomial (Fin 4) F) :
    M.det * algRes N' A' (linChangeHom M P) = algRes N A P :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_bezoutian.algRes_gl_equiv M hM hN hN' A A' hA hA' P

end FptGlobalOneForm


