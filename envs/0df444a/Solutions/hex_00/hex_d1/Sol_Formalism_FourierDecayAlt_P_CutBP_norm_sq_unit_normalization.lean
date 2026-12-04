-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.norm_sq_unit_normalization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:22:15.827227+00:00
-- url     : https://prove2.me/submissions/b0894195-8df3-4307-861d-520fb67fcf11

import Definitions.hex_f8.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Theorems.hex_fb.hex_73.Thm_Formalism_FourierDecayAlt_P_CutBP_norm_sq_const_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (h0 : 0 < TBB.jN2 p F)
    (ht : TBB.jN2 p F < ⊤) : TBB.jN2 p (unitF p F) = 1 := by
  unfold unitF
  rw [norm_sq_const_smul]
  have ht0 : 0 < (TBB.jN2 p F).toReal := ENNReal.toReal_pos h0.ne' ht.ne
  have hs : ‖((scF p F : ℝ) : ℂ)‖ ^ 2 = ((TBB.jN2 p F).toReal)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, scF, inv_pow, Real.sq_sqrt ht0.le]
  rw [hs, ENNReal.ofReal_inv_of_pos ht0, ENNReal.ofReal_toReal ht.ne]
  exact ENNReal.inv_mul_cancel h0.ne' ht.ne
end Formalism.FourierDecayAlt.P.CutBP
