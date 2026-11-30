-- Prove2me | Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
-- name    : SeveralComplexVariables_CauchyCoefficients
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:31:20.497711+00:00
-- url     : https://prove2.me/theorems/c20d1e53-ddfc-43c6-95ac-1088cc53f1cf
-- title:
--   Cauchy Coefficients
-- statement:
--   Definitions and structural lemmas for Cauchy Coefficients, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
namespace SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def cauchyKernel (m : Fin d → ℕ) (w z : Fin d → ℂ) : ℂ :=
  ∏ i, (z i - w i)⁻¹ ^ (m i + 1)
def cauchyTransform (f : (Fin d → ℂ) → E) (c : Fin d → ℂ) (R : Fin d → ℝ)
    (m : Fin d → ℕ) (w : Fin d → ℂ) : E :=
  ((2 * π * I : ℂ) ^ d)⁻¹ • torusIntegral (fun z => cauchyKernel m w z • f z) c R
def polydiscCauchyCoeffWithRadii (f : (Fin d → ℂ) → E) (c : Fin d → ℂ)
    (R : Fin d → ℝ) (m : Fin d → ℕ) : E := cauchyTransform f c R m c
def multiIndexList (m : Fin d → ℕ) : List (Fin d) :=
  (List.ofFn (fun i => List.replicate (m i) i)).flatten
def multiIndexDeriv (m : Fin d → ℕ) (f : (Fin d → ℂ) → E) : (Fin d → ℂ) → E :=
  iteratedPartialDeriv (multiIndexList m) f
variable [CompleteSpace E]
end SeveralComplexVariables
end


