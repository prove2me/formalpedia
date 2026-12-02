-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centered_frame_integrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:12:06.583797+00:00
-- url     : https://prove2.me/submissions/8dd06fdb-88f3-488a-a0c2-bff1dfab112b

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Theorems.hex_a8.hex_26.Thm_UnitaryProducts_PaperProof_phase_conjugation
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
theorem _root_.solution (K G V : 𝕄) (f g θ : ℝ)
    (hV : star V * V = 1) :
    star (Complex.exp ((θ : ℂ) * I) • V) *
        ((K - (f : ℂ) • (1 : 𝕄)) - (G - (g : ℂ) • (1 : 𝕄))) *
        (Complex.exp ((θ : ℂ) * I) • V) =
      star V * (K - G) * V - ((f - g : ℝ) : ℂ) • (1 : 𝕄) := by
  rw [phase_conjugation]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    hV, Complex.ofReal_sub, sub_smul]
  abel
end UnitaryProducts.PaperProof
