-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.main_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:25:56.058918+00:00
-- url     : https://prove2.me/submissions/27094c6b-a792-4330-a125-d5b133b429e0

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_48.hex_71.Thm_Formalism_MainNotions_Lnk_Mod_s_m
import Theorems.hex_71.hex_46.Thm_Formalism_MainNotions_Lnk_Mod_sum_aT
import Theorems.hex_6d.hex_aa.Thm_Formalism_MainNotions_Lnk_Mod_logOm_eq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
open Formalism.MainNotions.Lnk.Mod
variable (M : Mod Fm x) (hx : Fm.x1 < x) (u0 : M.e.A)
variable (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
namespace Formalism.MainNotions.Lnk.Mod
theorem _root_.solution (u : (Fm.D x (M.pt u0)).what₂.Word) :
    (Fm.L x (M.pt u0)).MAIN u = ∑ τ : ↥(Fm.TTn x), ((M.m : ℝ) * (ph (M.av τ.1 : ℝ) -
      (M.av τ.1 : ℝ) * (M.data N CH etaB eB ηv ev).logOm) -
      (M.av τ.1 : ℝ) * Real.log (((Fm.D x (M.pt u0)).mem u).A.T : ℝ)) := by
  unfold SizeData₂.MAIN
  rw [M.s_m u0, M.logOm_eq u0 N CH etaB eB ηv ev]
  exact M.sum_aT u0 (fun y => (M.m : ℝ) * (ph y - y * (M.data N CH etaB eB ηv ev).logOm) -
      y * Real.log (((Fm.D x (M.pt u0)).mem u).A.T : ℝ))
end Formalism.MainNotions.Lnk.Mod
