-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.rd_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T02:28:53.919412+00:00
-- url     : https://prove2.me/submissions/eca58aec-1053-4218-90fb-5691cd94aff2

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_57.hex_01.Thm_Formalism_FourierDecayAlt_P_Qx5_lie_bracket
import Theorems.hex_af.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx5_rd_ext
import Theorems.hex_aa.hex_c6.Thm_Formalism_REAL_withTop_enat_infty_add_one_le_infty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Qx2
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution {f : Mx k r → E} (hf : SmoothLev k r i D f) {g X Y : Mx k r} (hg : g ∈ Glev k r i ∩ D)
    (hX : inLieLev k r i X) (hY : inLieLev k r i Y) :
    RdV X (RdV Y f) g - RdV Y (RdV X f) g = RdV (X * Y - Y * X) f g := by
  obtain ⟨U, F, hU, hgU, hF, hfF⟩ := hf g hg
  have hFa : ContDiffAt ℝ ∞ F g := hF.contDiffAt (hU.mem_nhds hgU)
  have ext : ∀ Z, inLieLev k r i Z → ∀ x ∈ U, x ∈ Glev k r i → RdV Z f x = fderiv ℝ F x (x * Z) :=
    fun Z hZ x hx hxG => rd_ext hU hx hxG hZ hF hfF
  have hsm : ∀ Z : Mx k r, ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x (x * Z)) U := fun Z =>
    (hF.fderiv_of_isOpen hU withTop_enat_infty_add_one_le_infty).clm_apply (mulRightRealCLM Z).contDiff.contDiffOn
  have hc : DifferentiableAt ℝ (fderiv ℝ F) g :=
    (hFa.fderiv_right (m := ∞) withTop_enat_infty_add_one_le_infty).differentiableAt (by simp)
  have hd : ∀ Z W : Mx k r, fderiv ℝ (fun x => fderiv ℝ F x (x * Z)) g W
      = fderiv ℝ (fderiv ℝ F) g W (g * Z) + fderiv ℝ F g (W * Z) := by
    intro Z W
    have H := (hc.hasFDerivAt.clm_apply (mulRightRealCLM Z).hasFDerivAt).fderiv
    erw [H]
    exact add_comm _ _
  have e1 : RdV X (RdV Y f) g = fderiv ℝ (fun x => fderiv ℝ F x (x * Y)) g (g * X) :=
    rd_ext hU hgU hg.1 hX (hsm Y) (ext Y hY)
  have e2 : RdV Y (RdV X f) g = fderiv ℝ (fun x => fderiv ℝ F x (x * X)) g (g * Y) :=
    rd_ext hU hgU hg.1 hY (hsm X) (ext X hX)
  have e3 := ext _ (lie_bracket hX hY) g hgU hg.1
  have hsym : IsSymmSndFDerivAt ℝ F g :=
    hFa.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  have hs2 := hsym (g * X) (g * Y)
  rw [e1, e2, e3, hd, hd]
  simp only [Matrix.mul_sub, Matrix.mul_assoc, map_sub]
  erw [hs2]
  exact add_sub_add_left_eq_sub _ _ _
end Formalism.FourierDecayAlt.P.Qx5
