-- Prove2me | solution 1 for P2M_GlobalTheory_FinitePlacesProbe_monotonicity__02284ba0f071
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:39:20.200559+00:00
-- url     : https://prove2.me/submissions/66df7ce3-d440-43a1-9f04-05064ba1e442

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FpTiedIffExistsLeafFP
import Definitions.hex_ef.hex_6c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SigmaMonoInConstant
import Theorems.hex_b9.hex_23.Thm_GlobalTheory_FinitePlacesProbe_sigma_mono_in_constant
import Theorems.hex_47.hex_74.Thm_Formalism_L2_Indef_Tree_Sig0_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.FinitePlacesProbe
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace GlobalTheory.FinitePlacesProbe
theorem _root_.solution (O : FunData K Df) {C C' b : ℝ} (h0 : 0 ≤ C) (h : C ≤ C') (hb : 1 ≤ b) : O.bFP C b ≤ O.bFP C' b := by
  have h1 := sigma_mono_in_constant O h hb
  have h2 := Sig0_nonneg O C b
  have h3 := Real.log_nonneg hb
  have h4 : 0 ≤ C' := h0.trans h
  have h5 : 0 ≤ b := by linarith
  unfold FunData.bFP
  gcongr
end GlobalTheory.FinitePlacesProbe
