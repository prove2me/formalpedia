-- Prove2me | solution 2 for GlobalTheory.LevelPrimeUpper.eventually_rpow_ge_hundred_and_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:35:27.884805+00:00
-- url     : https://prove2.me/submissions/e00e8191-edec-456a-b08b-07c05ce87179

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_9a.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VanishingGramTermsBoundParams
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdmissibleRanksAllMembers
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNumAt
import Definitions.hex_8d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EventuallyConstructedPointHostSizeNumerical
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BinaryHermitianFormRepresentsTotallyPositive
import Definitions.hex_2f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FdegHCRowsMulSuperfactorialLeVandermondeStatement
import Definitions.hex_e9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CloudAddNodeLeTenBaseSizeStatement
import Definitions.hex_d5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceUpperBoundAllMembers
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelPrimeUpper
open Formalism.MainNotions.StandardLattice Finset
theorem _root_.solution (eps : ℝ) (he : 0 < eps) : ∃ x2 : ℝ, ∀ x, x2 ≤ x → 100 ≤ x ^ eps ∧ x ≤ Real.exp (x ^ (eps / 3)) := by
  have h1 : ∀ᶠ x in Filter.atTop, (100:ℝ) ≤ x ^ eps := (tendsto_rpow_atTop he).eventually_ge_atTop 100
  have h2 : ∀ᶠ x in Filter.atTop, ‖Real.log x‖ ≤ 1 * ‖x ^ (eps/3)‖ :=
    (isLittleO_log_rpow_atTop (by positivity)).bound one_pos
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, 0 < x := Filter.eventually_gt_atTop 0
  obtain ⟨x2, hx2⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨x2, fun x hx => ⟨(hx2 x hx).1, ?_⟩⟩
  obtain ⟨-, hl, hpos⟩ := hx2 x hx
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)] at hl
  calc x = Real.exp (Real.log x) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (x ^ (eps/3)) := Real.exp_le_exp.mpr (le_trans (le_abs_self _) hl)
