-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.model_slopes_five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:03:03.083444+00:00
-- url     : https://prove2.me/submissions/c4917cd3-07d1-43f3-9d25-201fdc8e0516

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_d2.hex_c5.Thm_Formalism_MainNotions_Lnk_Mod_s_sc
import Theorems.hex_48.hex_71.Thm_Formalism_MainNotions_Lnk_Mod_s_m
import Theorems.hex_80.hex_23.Thm_Formalism_MainNotions_Lnk_Mod_s_k
import Theorems.hex_85.hex_f2.Thm_Formalism_MainNotions_Lnk_Mod_s_n
import Theorems.hex_3d.hex_78.Thm_Formalism_MainNotions_Lnk_Mod_point_base_constants_eq
import Theorems.hex_f6.hex_f6.Thm_Formalism_MainNotions_Lnk_Mod_s_card
import Theorems.hex_b4.hex_fe.Thm_Formalism_MainNotions_Lnk_Mod_Ee_eq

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
include hx
namespace Formalism.MainNotions.Lnk.Mod
theorem _root_.solution (C : Consts) (h : ∀ u0 : M.e.A, SlopesN_at (Fm.L x (M.pt u0)) C.cSl1) :
    QuotientSlopeBoundsWith (M.data N CH etaB eB ηv ev) C ((Fm.L x M.i0).sc.X'' (Fm.D x M.i0).R.n) := by
  intro u0 u
  obtain ⟨h1, h2⟩ := h u0 u
  unfold LoU at h2
  rw [M.Ee_eq u0 N CH etaB eB ηv ev u, M.s_m u0, M.point_base_constants_eq hx u0] at h1
  rw [M.Ee_eq u0 N CH etaB eB ηv ev u, M.s_card u0, M.s_m u0, M.s_sc hx u0, M.s_k u0, M.s_n u0] at h2
  exact ⟨h1, h2⟩
end Formalism.MainNotions.Lnk.Mod
