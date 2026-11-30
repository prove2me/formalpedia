-- Prove2me | Definitions.hex_56.hex_12.Def_SeveralComplexVariables_CauchyRiemann
-- name    : SeveralComplexVariables_CauchyRiemann
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T04:40:33.296071+00:00
-- url     : https://prove2.me/theorems/5612bc96-262e-4ae5-9f20-18ea324c6eff
-- title:
--   Cauchy Riemann
-- statement:
--   Definitions and structural lemmas for Cauchy Riemann, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyRiemann.lean

module
public import Mathlib.Analysis.Complex.Conformal
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
namespace SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
def wirtingerDeriv (i : ι) (f : (ι → ℂ) → F) (z : ι → ℂ) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f z (Pi.single i 1) - I • fderiv ℝ f z (Pi.single i I))
def conjWirtingerDeriv (i : ι) (f : (ι → ℂ) → F) (z : ι → ℂ) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f z (Pi.single i 1) + I • fderiv ℝ f z (Pi.single i I))
variable [CompleteSpace F]
end SeveralComplexVariables
end


