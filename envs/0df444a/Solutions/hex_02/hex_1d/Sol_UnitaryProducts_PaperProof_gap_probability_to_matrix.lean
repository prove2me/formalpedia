-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_probability_to_matrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:42:23.198719+00:00
-- url     : https://prove2.me/submissions/13d0f98c-b62e-4f9f-a14b-ebad62864698

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_c2.hex_49.Thm_UnitaryProducts_PaperProof_gap_probability_to_operator
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {P Q U : 𝕄}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hU : U ∈ unitary 𝕄)
    {η : ℝ} (hη : 0 ≤ η)
    (hGA : ∀ ψ : EuclideanSpace ℂ (Fin (d + 1)), ‖ψ‖ = 1 →
      𝒯 P ψ = ψ →
      1 - ‖𝒯 Q (𝒯 U ψ)‖ ^ 2 ≤ η ^ 2) :
    ‖(1 - Q) * U * P‖ ≤ η := by
  have h := gap_probability_to_operator
    ⟨hP.isIdempotentElem.map 𝒯, hP.isSelfAdjoint.map 𝒯⟩
    ⟨hQ.isIdempotentElem.map 𝒯, hQ.isSelfAdjoint.map 𝒯⟩
    (Unitary.map_mem 𝒯 hU) hη hGA
  rw [← Matrix.l2_opNorm_toEuclideanCLM ((1 - Q) * U * P)]
  simpa only [map_mul, map_sub, map_one] using h
end UnitaryProducts.PaperProof
