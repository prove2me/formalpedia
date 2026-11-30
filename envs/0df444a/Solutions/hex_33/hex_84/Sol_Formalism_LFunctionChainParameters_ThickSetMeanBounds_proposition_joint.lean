-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.ThickSetMeanBounds.proposition_joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T03:22:17.780906+00:00
-- url     : https://prove2.me/submissions/fb7f571d-47e9-49b7-8c0d-b11ea9cf12b9

import Definitions.hex_22.hex_e3.Def_Formalism_SizeWindowBrackets_GrowthBoundGivesRiemannHypothesis
import Definitions.hex_30.hex_c5.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_RiemannHypothesisOfPowerBound
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_4b.hex_30.Def_Formalism_ThickAverageLoss_ThickAverageProofs_Balance
import Definitions.hex_02.hex_8e.Def_Formalism_ThickAverageLoss_ThickAverageProofs_ThickAverage
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Mathlib.NumberTheory.Chebyshev
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Theorems.hex_51.hex_93.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_proposition_size_bound
import Theorems.hex_17.hex_57.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_growthInequality
import Theorems.hex_0d.hex_91.Thm_Formalism_LFunctionChainParameters_ConditionalMainTheorem_riemann_hypothesis_of_power_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.ThickSetMeanBounds
open Formalism Formalism.D5 Formalism.LFunctionChainParameters.characterSumData
namespace Formalism.LFunctionChainParameters.ThickSetMeanBounds
theorem _root_.solution : RiemannHypothesisOfBalanceAndGrowthData := by
  intro hBal C ε₁ hε₁ hIn
  apply Formalism.LFunctionChainParameters.ConditionalMainTheorem.riemann_hypothesis_of_power_bound (C + 3) ε₁ hε₁
  intro ε hε hεl
  obtain ⟨x₀, hx₀⟩ := hIn ε hε hεl
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨H, i1, i2, i3, D, ell, N, m, TT, T2, a, w, b, b', η, X', θ, Cd, CL, Err, k, aE, hD, hH, hS, hW⟩ := hx₀ x hx
  have ht := growthInequality (hBal H) D hD ell N m TT T2 a w x ε b b' η X' θ Cd CL Err hH hS
  exact proposition_size_bound C ε x (Fintype.card H) TT.card T2.card m b k aE Err (Gz x) hW ht
end Formalism.LFunctionChainParameters.ThickSetMeanBounds
