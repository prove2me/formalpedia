-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.FFS.smooth_operators_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:39:31.902072+00:00
-- url     : https://prove2.me/submissions/11f6d125-53fa-492b-a2a0-0b7ed9400c16

import Definitions.hex_b7.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable2
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_ca.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableLoc
import Theorems.hex_95.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_locSm_of_ckOn
import Theorems.hex_a8.hex_20.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_locSm_smul
import Theorems.hex_8e.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_locSm_clm
import Theorems.hex_6d.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_locSm_listSum
import Theorems.hex_99.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_ckOn_Rw_top
import Theorems.hex_66.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_locSm_smoothLev
import Theorems.hex_9f.hex_d6.Thm_Formalism_FourierDecayAlt_P_B5_GV_closed
import Theorems.hex_ef.hex_41.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_coef
import Theorems.hex_62.hex_03.Thm_Formalism_FourierDecayAlt_P_JFxG_ckOn_Rw_top
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_d2.hex_30.Thm_Formalism_FourierDecayAlt_P_MinorPolynomials_ckOn_Rw_top
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8c.hex_ad.Thm_Formalism_FourierDecayAlt_P_WordLiftInduction_word


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.FFS
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.JA.FFS
theorem _root_.solution : SmoothOps := by
  intro k r Wp Wq _ _ _ _ _ D Θ O hO hOP hΘ f hf hs
  have hsupp : closure {g | g ∈ B.GV k r ∧ f g ≠ 0} ⊆ B.GPos D := by
    intro x hx
    have hxG : x ∈ B.GV k r :=
      (Formalism.FourierDecayAlt.P.B5.GV_closed (k := k) (r := r)).closure_subset_iff.2 (fun y hy => hy.1) hx
    have hxT : x ∈ tsupport f := closure_mono (fun y hy => hy.2) hx
    exact hOP x (hs hxT) hxG
  constructor
  · apply locSm_smoothLev
    intro g₀ hg₀ hg₀O
    apply locSm_listSum
    intro T hT
    exact locSm_clm (locSm_of_ckOn (hΘ T hT).1 (hOP g₀ hg₀O hg₀))
      (locSm_of_ckOn (ckOn_Rw_top hf T.word T.word_lie) hg₀)
  · apply locSm_smoothLev
    intro g₀ hg₀ hg₀O
    apply locSm_listSum
    intro T hT
    apply locSm_smul
    have hc : B.CkOn ⊤ (B.GV k r) (fun x => T.coefAdj x (f x)) :=
      Formalism.FourierDecayAlt.P.B5.ckOn_coef (hΘ T hT).2 hf hsupp
    exact locSm_of_ckOn (ckOn_Rw_top hc T.word.reverse
      (fun X hX => T.word_lie X (List.mem_reverse.1 hX))) hg₀
end Formalism.FourierDecayAlt.P.CutMP.JA.FFS
