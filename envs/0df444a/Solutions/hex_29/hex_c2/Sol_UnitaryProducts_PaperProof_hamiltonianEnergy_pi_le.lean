-- Prove2me | solution 1 for UnitaryProducts.PaperProof.hamiltonianEnergy_pi_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:22:47.253234+00:00
-- url     : https://prove2.me/submissions/9c1099ba-1f79-42bc-92da-21a10d0f783d

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Theorems.hex_f4.hex_e1.Thm_UnitaryProducts_PaperProof_hamiltonianEnergy_pi_bound
public import Theorems.hex_70.hex_2a.Thm_UnitaryProducts_Corrector_frameBound_center_pi
public import Theorems.hex_38.hex_1f.Thm_UnitaryProducts_Corrector_frameBound_frameLip_pi
public import Theorems.hex_32.hex_c2.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameBound
public import Theorems.hex_af.hex_2d.Thm_UnitaryProducts_Paper_paperFrameMult_deriv_eq_series
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set Real
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H Hd : ℝ → 𝕄) {L : ℝ}
    (hder : HasLipschitzDerivative H Hd L) :
    cellConstant π = 1 / (2 * π) - 1 / π ^ 2 ∧
    frameMult π = 1 / π ^ 2 ∧
    deriv frameMult π = 1 / (4 * π) - 2 / π ^ 3 ∧
    hamiltonianEnergy π L H ≤ (116 / 1000 : ℝ) * unitSupNorm Hd +
      (143 / 1000 : ℝ) * L + (61 / 1000 : ℝ) * unitSupNorm Hd ^ 2 := by
  obtain ⟨hd, hlip⟩ := hder
  have hw : π < 2 * π := by linarith [pi_pos]
  refine ⟨?_, ?_, ?_, hamiltonianEnergy_pi_bound H Hd hd hlip⟩
  · rw [cellConstant_eq_frameBound pi_pos.le hw, frameBound_center_pi]
  · rw [paperFrameMult_eq_series pi_pos.le hw, frameBound_frameLip_pi.1]
  · rw [paperFrameMult_deriv_eq_series pi_pos.le hw]
    have hvalue := congrArg (fun x : ℝ ↦ x / 2) frameBound_frameLip_pi.2
    convert hvalue using 1 <;> ring
end UnitaryProducts.PaperProof
