-- Prove2me | Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
-- name    : Carlson_R_AssociatedRecurrence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:57:31.371048+00:00
-- url     : https://prove2.me/theorems/3f979cf9-98c9-48eb-8c21-f14e101232de
-- title:
--   Associated Recurrence
-- statement:
--   Definitions and structural lemmas for Associated Recurrence, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical Topology
@[expose] public section
noncomputable section CarlsonR
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonAssociatedRecurrenceResidual (a : ℂ) (b z : ι → ℂ) : ℂ :=
  ∑ n ∈ Finset.range (Fintype.card ι + 1),
    (carlsonAssociatedRecurrencePolynomial n a ((∑ i, b i) - a) b).eval z *
      regCarlsonRIntegral (-a - n) b z
def carlsonAssociatedRecurrenceKernel (a : ℂ) (b z : ι → ℂ) (w : ℂ) : ℂ :=
  w ^ a * ∏ i, (1 + w * z i) ^ (1 - b i)
end DirichletTransform
end CarlsonR


