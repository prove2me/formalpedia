-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frame_path_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:11:08.339153+00:00
-- url     : https://prove2.me/submissions/fc84cc79-dd58-4c7c-849a-ba7eec37a857

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Theorems.hex_20.hex_7e.Thm_UnitaryProducts_Paper_hasDerivAt_evolution_adjoint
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
theorem _root_.solution {K G U V : ℝ → 𝕄} {t : ℝ}
    (hK : (K t).IsHermitian)
    (hU : HasDerivAt U (-I • (K t * U t)) t)
    (hV : HasDerivAt V (-I • (G t * V t)) t)
    (hVV : V t * star (V t) = 1) :
    HasDerivAt (fun u ↦ star (U u) * V u)
      (I • (star (U t) * V t * frameIntegrand K G V t)) t := by
  have hcancel : star (U t) * V t * frameIntegrand K G V t =
      star (U t) * (K t - G t) * V t := by
    simp only [frameIntegrand, mul_assoc]
    rw [← mul_assoc (V t) (star (V t)), hVV, one_mul]
  rw [hcancel]
  refine (((hasDerivAt_evolution_adjoint hK hU).mul hV).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [mul_smul_comm, smul_mul_assoc, neg_smul, mul_sub, sub_mul,
    smul_sub, mul_assoc, mul_neg]
  abel
end UnitaryProducts.PaperProof
