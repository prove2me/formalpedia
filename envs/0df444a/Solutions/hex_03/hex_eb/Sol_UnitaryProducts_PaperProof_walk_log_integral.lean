-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_log_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:13:34.89407+00:00
-- url     : https://prove2.me/submissions/449ce6af-f0fb-4967-a046-a6e616553a3c

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Theorems.hex_81.hex_0e.Thm_UnitaryProducts_PaperProof_walk_log_centered_integral
public import Theorems.hex_77.hex_f9.Thm_UnitaryProducts_Prose_evol_sub_scalar_one


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H W : 𝕄} (μ : ℝ)
    (hH : (H - (μ : ℂ) • 1).IsHermitian)
    (hn : ‖H - (μ : ℂ) • 1‖ < π)
    (he : evol H 1 = W)
    (hcut : spectrum ℂ (evol (H - (μ : ℂ) • 1) 1) ⊆ Complex.slitPlane) :
    H = (μ : ℂ) • 1 + I •
      (∫ u : ℝ in (0 : ℝ)..1,
        (Complex.exp (I * (μ : ℂ)) • W - 1) *
          walkLogResolvent (Complex.exp (I * (μ : ℂ)) • W) u) := by
  have hphase : evol (H - (μ : ℂ) • 1) 1 =
      Complex.exp (I * (μ : ℂ)) • W := by
    rw [evol_sub_scalar_one, he]
  have hi := walk_log_centered_integral hH hn hphase hcut
  rw [← hi]
  abel
end UnitaryProducts.PaperProof
