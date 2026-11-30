-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.tieGlobal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:16:14.613428+00:00
-- url     : https://prove2.me/submissions/3b53143b-8a86-4911-9f7e-7e9b010eebee

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_c5.hex_a6.Thm_Formalism_MainNotions_Lnk_GamL_eq
import Theorems.hex_d2.hex_c5.Thm_Formalism_MainNotions_Lnk_Mod_s_sc
import Theorems.hex_80.hex_23.Thm_Formalism_MainNotions_Lnk_Mod_s_k
import Theorems.hex_85.hex_f2.Thm_Formalism_MainNotions_Lnk_Mod_s_n
import Theorems.hex_af.hex_85.Thm_Formalism_MainNotions_Lnk_Mod_s_La
import Theorems.hex_3d.hex_78.Thm_Formalism_MainNotions_Lnk_Mod_point_base_constants_eq
import Theorems.hex_ba.hex_2a.Thm_Formalism_MainNotions_Lnk_Mod_s_Nc
import Theorems.hex_53.hex_c8.Thm_Formalism_MainNotions_Lnk_Mod_s_dl
import Theorems.hex_62.hex_0a.Thm_Formalism_MainNotions_Lnk_Mod_s_v
import Theorems.hex_a2.hex_41.Thm_Formalism_MainNotions_Lnk_Mod_s_lg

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
variable (M : Mod Fm x) (hx : Fm.x1 < x)
variable (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
include hx
namespace Formalism.MainNotions.Lnk.Mod
theorem _root_.solution : TieGlobal Fm x M.pt (M.data N CH etaB eB ηv ev) ((Fm.L x M.i0).sc.X'' (Fm.D x M.i0).R.n)
    (Fm.L x M.i0).etaSz (Fm.L x M.i0).sc.X' := fun u0 =>
  ⟨(congrArg Scale.a (M.s_sc hx u0)).symm, (congrArg Scale.b (M.s_sc hx u0)).symm,
    (congrArg Scale.b' (M.s_sc hx u0)).symm, (M.s_k u0).symm, (congrArg Scale.L (M.s_sc hx u0)).symm,
    (M.s_La hx u0).symm, (M.point_base_constants_eq hx u0).symm, (M.s_Nc hx u0).symm, rfl, (M.s_dl u0).symm, (M.s_v u0).symm,
    (M.s_lg u0).symm, congrArg Real.log (GamL_eq Fm hx _ _), by rw [M.s_sc hx u0, M.s_n u0],
    Fm.eta_eq x _ _, (congrArg Scale.X' (M.s_sc hx u0)).symm⟩
end Formalism.MainNotions.Lnk.Mod
