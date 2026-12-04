-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.J_eq_zero_of_not_present
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:22:14.461364+00:00
-- url     : https://prove2.me/submissions/4dbfb122-6e08-4439-b5bd-1a8dfcfa8957

import Definitions.hex_88.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmu
import Definitions.hex_d5.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDeg
import Theorems.hex_46.hex_92.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_JFam_J_of_hc
import Theorems.hex_30.hex_84.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_JFam_J_of_not_hc
import Theorems.hex_fd.hex_50.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_coef_eq_zero_of
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu
theorem _root_.solution (Bs : B.RealPlaceData P.k P.r Wp Wq) (F : JFam P.k P.r Wp Wq)
    (μ : Fin (2 * P.r + P.k + 1) → ℤ) (h : ¬ Present F μ) : F.J Bs μ = 0 := by
  by_cases hc : Formalism.QuantumDeterminants.IsHCParam (lamOf F.sh μ)
  · rw [JFam.J_of_hc Bs F μ hc]
    apply coef_eq_zero_of
    by_contra h'
    push Not at h'
    exact h ⟨hc, h'.1, h'.2⟩
  · exact JFam.J_of_not_hc Bs F μ hc
end Formalism.FourierDecayAlt.P.CutBP.Jmu
