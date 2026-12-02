-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centeredDuhamel_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:25:07.284233+00:00
-- url     : https://prove2.me/submissions/3dc9dfad-f11e-44ac-a6a3-702e62004059

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_87.hex_12.Thm_UnitaryProducts_PaperProof_continuous_centeredConjugation
public import Theorems.hex_99.hex_d7.Thm_UnitaryProducts_PaperProof_centeredRemainder_commutator_boundary

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (Ω D : 𝕄) :
    centeredDuhamel Ω D =
      (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evol Ω (-τ) * D * evol Ω τ) ∧
    centeredRemainder Ω D =
      -I • (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∫ σ in (0 : ℝ)..τ, evol Ω (-σ) * D * evol Ω σ) ∧
    adL Ω (centeredRemainder Ω D) = D - centeredDuhamel Ω D := by
  refine ⟨rfl, rfl, ?_⟩
  rw [centeredRemainder_commutator_boundary,
    intervalIntegral.integral_sub
      ((continuous_centeredConjugation Ω D).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const]
  norm_num only [show (1 / 2 : ℝ) - -1 / 2 = 1 by norm_num, one_smul]
  simp only [centeredDuhamel, neg_div]
  abel
end UnitaryProducts.PaperProof
