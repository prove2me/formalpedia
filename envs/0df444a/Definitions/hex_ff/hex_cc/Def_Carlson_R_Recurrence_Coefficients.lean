-- Prove2me | Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
-- name    : Carlson_R_Recurrence_Coefficients
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:25:50.493827+00:00
-- url     : https://prove2.me/theorems/ffcc29d1-0bbe-464e-9423-9e00a8e6b79a
-- title:
--   Coefficients
-- statement:
--   Definitions and structural lemmas for Coefficients, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Analysis.Analytic.Polynomial
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonElementarySymmetric (n : ℕ) (z : ι → ℂ) : ℂ :=
  (MvPolynomial.esymm ι ℂ n).eval z
def carlsonAssociatedRecurrenceCoeff
    (n : ℕ) (a a' : ℂ) (b z : ι → ℂ) : ℂ :=
  (ascPochhammer ℂ n).eval a *
    (ascPochhammer ℂ (Fintype.card ι - n)).eval (a' - Fintype.card ι) /
      (a * (a' - Fintype.card ι)) *
    ((a + n) * carlsonElementarySymmetric n z -
      ∑ i, b i * z i * (MvPolynomial.pderiv i
        (MvPolynomial.esymm ι ℂ n)).eval z)
def carlsonAssociatedRecurrencePolynomial
    (n : ℕ) (a a' : ℂ) (b : ι → ℂ) : MvPolynomial ι ℂ :=
  if n = 0 then
    MvPolynomial.C ((ascPochhammer ℂ (Fintype.card ι - 1)).eval
      (a' - Fintype.card ι + 1))
  else if n = Fintype.card ι then
    MvPolynomial.C (-(ascPochhammer ℂ (Fintype.card ι - 1)).eval (a + 1)) *
      MvPolynomial.esymm ι ℂ n
  else
    MvPolynomial.C ((ascPochhammer ℂ (n - 1)).eval (a + 1) *
      (ascPochhammer ℂ (Fintype.card ι - n - 1)).eval
        (a' - Fintype.card ι + 1)) *
      (MvPolynomial.C (a + n) * MvPolynomial.esymm ι ℂ n -
        ∑ i, MvPolynomial.C (b i) * MvPolynomial.X i *
          MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n))
end DirichletTransform


