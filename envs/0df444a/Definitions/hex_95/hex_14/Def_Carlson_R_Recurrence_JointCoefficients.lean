-- Prove2me | Definitions.hex_95.hex_14.Def_Carlson_R_Recurrence_JointCoefficients
-- name    : Carlson_R_Recurrence_JointCoefficients
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T01:57:23.683481+00:00
-- url     : https://prove2.me/theorems/95141ec9-2b10-44a6-864b-273a4e729010
-- title:
--   Joint Coefficients
-- statement:
--   Definitions and structural lemmas for Joint Coefficients, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/JointCoefficients.lean

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_21.hex_c6.Def_SeveralComplexVariables_PolynomialDerivatives
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonRecurrencePoint (a : ℂ) (b z : ι → ℂ) : Option (ι ⊕ ι) → ℂ :=
  fun i => i.elim a (Sum.elim b z)
def recurrencePochhammer (n : ℕ) (p : MvPolynomial (Option (ι ⊕ ι)) ℂ) :=
  (ascPochhammer ℂ n).eval₂ MvPolynomial.C p
def carlsonAssociatedRecurrenceJointPolynomial (n : ℕ) : MvPolynomial (Option (ι ⊕ ι)) ℂ :=
  let a : MvPolynomial (Option (ι ⊕ ι)) ℂ := MvPolynomial.X none
  let b : ι → MvPolynomial (Option (ι ⊕ ι)) ℂ := fun i => MvPolynomial.X (some (.inl i))
  let a' := (∑ i, b i) - a
  let lift : MvPolynomial ι ℂ → MvPolynomial (Option (ι ⊕ ι)) ℂ :=
    MvPolynomial.rename (fun i => some (Sum.inr i))
  if n = 0 then recurrencePochhammer (Fintype.card ι - 1)
    (a' - (Fintype.card ι : MvPolynomial (Option (ι ⊕ ι)) ℂ) + 1)
  else if n = Fintype.card ι then
    -recurrencePochhammer (Fintype.card ι - 1) (a + 1) * lift (MvPolynomial.esymm ι ℂ n)
  else
    recurrencePochhammer (n - 1) (a + 1) *
      recurrencePochhammer (Fintype.card ι - n - 1)
        (a' - (Fintype.card ι : MvPolynomial (Option (ι ⊕ ι)) ℂ) + 1) *
      ((a + (n : MvPolynomial (Option (ι ⊕ ι)) ℂ)) * lift (MvPolynomial.esymm ι ℂ n) -
        ∑ i, b i * MvPolynomial.X (some (.inr i)) *
          lift (MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n)))
end DirichletTransform


