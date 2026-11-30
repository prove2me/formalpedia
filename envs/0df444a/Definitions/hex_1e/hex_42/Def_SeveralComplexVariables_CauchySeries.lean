-- Prove2me | Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
-- name    : SeveralComplexVariables_CauchySeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:49:22.909546+00:00
-- url     : https://prove2.me/theorems/1e422432-0b5d-49d9-88a9-a370ca7f01f6
-- title:
--   Cauchy Series
-- statement:
--   Definitions and structural lemmas for Cauchy Series, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


set_option autoImplicit true
@[expose] public section
@[expose] public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
namespace SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
noncomputable def multiIndexMonomial {d n : ℕ} (m : Fin d → ℕ)
    (hm : ∑ i, m i = n) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => (Fin d → ℂ)) ℂ := by
  let e : (Σ i, Fin (m i)) ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hm)
  exact ((ContinuousMultilinearMap.mkPiAlgebra ℂ (Σ i, Fin (m i)) ℂ).compContinuousLinearMap
    (fun q => ContinuousLinearMap.proj q.1)).domDomCongr e
noncomputable def polydiscCauchyCoeff {d : ℕ} (f : (Fin d → ℂ) → E)
    (c : Fin d → ℂ) (R : ℝ) (m : Fin d → ℕ) : E :=
  ((2 * π * I : ℂ) ^ d)⁻¹ • torusIntegral
    (fun z => (∏ i, (z i - c i)⁻¹ ^ (m i + 1)) • f z) c (fun _ => R)
noncomputable def polydiscCauchySeries {d : ℕ} (f : (Fin d → ℂ) → E)
    (c : Fin d → ℂ) (R : ℝ) : FormalMultilinearSeries ℂ (Fin d → ℂ) E := fun n =>
  ∑ m : Finset.Nat.antidiagonalTuple d n,
    (multiIndexMonomial (m : Fin d → ℕ)
      (Finset.Nat.mem_antidiagonalTuple.mp m.property)).smulRight
        (polydiscCauchyCoeff f c R m)
noncomputable def polydiscCauchyTerm {d : ℕ} (f : (Fin d → ℂ) → E)
    (c h : Fin d → ℂ) (n : ℕ) (z : Fin d → ℂ) : E :=
  (∑ m : Finset.Nat.antidiagonalTuple d n,
    (∏ i, h i ^ (m : Fin d → ℕ) i) *
      ∏ i, (z i - c i)⁻¹ ^ ((m : Fin d → ℕ) i + 1)) • f z
end SeveralComplexVariables
end


