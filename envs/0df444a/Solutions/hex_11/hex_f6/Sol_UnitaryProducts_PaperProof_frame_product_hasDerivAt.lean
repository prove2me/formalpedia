-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frame_product_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:11:36.955584+00:00
-- url     : https://prove2.me/submissions/38211b90-1acc-48ed-be36-c83654720c53

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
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
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {Q S : ℝ → 𝕄} {B : 𝕄} {t : ℝ}
    (hQ : HasDerivAt Q (I • (Q t * B)) t) (hS : HasDerivAt S B t) :
    HasDerivAt (fun u ↦ Q u * S u) (Q t * B + I • (Q t * B * S t)) t := by
  refine ((hQ.mul hS).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [smul_mul_assoc, add_comm]
end UnitaryProducts.PaperProof
