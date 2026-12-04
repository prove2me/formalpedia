-- Prove2me | solution 1 for Formalism.L2.DIV.linkDIV_L2R_face
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:03:54.41998+00:00
-- url     : https://prove2.me/submissions/4c8d254e-3b35-4eaf-ba99-28f5f6d4e2a1

import Mathlib
import Definitions.hex_b4.hex_fa.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEight
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_36.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_FaceOf3
import Definitions.hex_9c.hex_33.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Col
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_8f.hex_d6.Thm_Formalism_L2_DIV_divClausesR_of
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_6a.hex_a5.Thm_P2M_Formalism_L2_Indef_Examples__four_wf0_f09ec81eba5b
import Theorems.hex_e0.hex_aa.Thm_P2M_Formalism_L2_Indef_Examples__four_wf1_910da18cdf10
import Theorems.hex_12.hex_4b.Thm_P2M_Formalism_L2_Indef_Examples__three_wf0_e39c78b3882a
import Theorems.hex_8d.hex_9e.Thm_P2M_Formalism_L2_Indef_Examples__three_wf1_0926f3d3ec2d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.DIV
theorem _root_.solution [IsTotallyComplex K] {Bs : DefBase K} {A : DefAmb Bs} {fc : DefSub A → DefFace Bs} {cf : ConvFace Bs} {C CH : ℝ}
    (Pk : IndefPkgR A fc cf C CH) (wf0 : (fc Pk.Zs).Df0.WF) (wf1 : (fc Pk.Zs).Df1.WF)
    {Pl : Type} [Fintype Pl] [DecidableEq Pl] (R : RecNums Bs.J Pl) (u : (fc Pk.Zs).Dc.Mem)
    (Nu : Submodule (𝓞 K) (Fin ((fc Pk.Zs).Dc.a u) → K)) (sg : HeightOneSpectrum (𝓞 K) → ℝ)
    (I : DivInputsR Pk.core R u Nu sg) : DivClausesR Pk.core R u Nu sg :=
  divClausesR_of wf0 wf1 Pk.core R u Nu sg I
end Formalism.L2.DIV
