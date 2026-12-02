-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.char_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:54:34.298676+00:00
-- url     : https://prove2.me/submissions/d94a91da-17d5-4a44-8caf-77272c54aa0d

import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c6.hex_df.Def_Lemmata_GeneralBFactLeftBisAlt_Imports
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Theorems.hex_f5.hex_c7.Thm_Formalism_MainNotions_LnkBr_aOf_cOf
import Theorems.hex_56.hex_76.Thm_Formalism_MainNotions_LnkBr_prim_spec
import Theorems.hex_e4.hex_42.Thm_Formalism_MainNotions_LnkBr_prim_val
import Theorems.hex_95.hex_07.Thm_Formalism_MainNotions_LnkBr_GPsi_eq
import Theorems.hex_d4.hex_8d.Thm_Formalism_MainNotions_LnkBr_cOf_chC
import Theorems.hex_d2.hex_53.Thm_Formalism_MainNotions_LnkBr_cOf_psC
import Theorems.hex_09.hex_46.Thm_Formalism_MainNotions_LnkBr_cOf_chpsC
import Theorems.hex_c0.hex_40.Thm_Formalism_MainNotions_Lnk_log_deriv_L_one_congr_primitive
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_a6.hex_d2.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_induces_ch
import Theorems.hex_7c.hex_39.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_induces_chps
import Theorems.hex_b0.hex_ba.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_induces_ps
import Theorems.hex_b2.hex_08.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_prim_isCharED
import Theorems.hex_c9.hex_40.Thm_Formalism_MainNotions_Lnk_Mod_hAD
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cc.hex_dd.Thm_Formalism_MainNotions_Lnk_logDerivative_at_one_eq
import Theorems.hex_21.hex_6c.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Lp_chC_eq
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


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
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
open Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.LnkBr
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {D : D7} (L : SizeData₂ D) (x eps c6 C5 : ℝ) : Char_at L x eps c6 C5 := by
  intro e AD' he hAD
  subst he
  obtain rfl := eq_of_heq hAD
  refine ⟨Formalism.MainNotions.LnkBr.ell D, ?_, ?_, ?_, ?_⟩
  · intro ψ _ N _ χ hχ hv
    show Lp D (cOf D ψ) = _
    unfold Lp
    refine (log_deriv_L_one_congr_primitive χ (prim D (cOf D ψ)).2 hχ (prim_spec D _).1 (fun n hn => ?_)).symm
    rw [hv n hn, prim_val D _ n hn, aOf_cOf]
    rfl
  · rw [L.logDerivative_at_one_eq]
    show _ = (Lp D (cOf D Formalism.LFunctionChainParameters.characterSumData.chC)).re
    rw [cOf_chC, Lp_chC_eq]
    rfl
  · intro hT ψ y hy
    have h1 := GPsi_eq D ψ y
    have h2 := hT _ (prim D (cOf D ψ)).2 (GlobalTheoryTheory.ConductorDivisibility.jnt_prim_isCharED D (cOf D ψ)) y hy
    calc ‖GPsi (Formalism.MainNotions.arithOf D.host.toHostRaw) (Formalism.MainNotions.LnkBr.ell D) ψ y‖ = ‖Gc D (cOf D ψ) y‖ := congrArg _ h1
      _ ≤ _ := h2
  · intro hQ ψ hψ
    obtain ⟨B1, B2, B3⟩ := hQ
    have h1 := GPsi_eq D ψ x
    have key : ‖Gc D (cOf D ψ) x‖ ≤ x ^ ((1 : ℝ) / 2 + eps) ∧ ‖Lp D (cOf D ψ)‖ ≤ C5 * Real.log x := by
      rcases hψ with rfl | rfl | rfl
      · rw [cOf_psC]; exact B1 _ _ (GlobalTheoryTheory.ConductorDivisibility.jnt_induces_ps D _ (prim_spec D _))
      · rw [cOf_chC]; exact B2 _ _ (GlobalTheoryTheory.ConductorDivisibility.jnt_induces_ch D _ (prim_spec D _))
      · rw [cOf_chpsC]; exact B3 _ _ (GlobalTheoryTheory.ConductorDivisibility.jnt_induces_chps D _ (prim_spec D _))
    exact ⟨(congrArg norm h1).trans_le key.1, key.2⟩
end Formalism.MainNotions.Lnk
