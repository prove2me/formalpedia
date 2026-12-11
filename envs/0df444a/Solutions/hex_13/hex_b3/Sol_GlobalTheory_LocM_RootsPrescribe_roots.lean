-- Prove2me | solution 1 for GlobalTheory.LocM.RootsPrescribe.roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-11T04:59:04.52074+00:00
-- url     : https://prove2.me/submissions/4d0de34c-a742-4075-b0ac-b8fa09ca5f9d

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_40.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimTrivialOfMult
import Definitions.hex_31.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLimitPointTateIsoSequence
import Definitions.hex_3d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartRootsHolds
import Theorems.hex_d7.hex_37.Thm_GlobalTheory_LocM_RootsPrescribe_exists_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_78.hex_1d.Thm_GlobalTheory_CompleteBaseExpansion_exists_limit
import Theorems.hex_03.hex_bd.Thm_GlobalTheory_Ex_TateLimit_exists_limit
import Theorems.hex_f2.hex_20.Thm_GlobalTheory_FormalValue_exists_limit
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_75.hex_f4.Thm_GlobalTheory_GroupGlue_exists_one
import Theorems.hex_0c.hex_f0.Thm_GlobalTheory_Idele_exists_limit
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_df.hex_09.Thm_GlobalTheory_LocalEmb_exists_limit
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.RootsPrescribe
namespace GlobalTheory.LocM.RootsPrescribe
theorem _root_.solution : GlobalTheory.LocM.Cht.RootsSt := by
  intro E _ _ _ H Dw l k _ Q _ act e I z hpq hz hzp hA
  have hM : 0 < l.M := by have := l.three_le; omega
  have key := fun j : ℕ => exists_one l I hpq j.factorial_pos (hz _ (Nat.mul_pos l.A_pos j.factorial_pos))
    ((hzp _ _ l.A_pos j.factorial_pos).trans hA)
  choose J hJ hJA hJM using key
  obtain ⟨I', hI'⟩ := GlobalTheory.Ex.TateLimit.exists_limit E H Dw k Q act e J
  refine ⟨I', fun n hn => ?_, fun a => ?_, fun a ha => ?_⟩
  · obtain ⟨j, hj, -, h⟩ := hI' n hn n
    obtain ⟨t, ht⟩ : n ∣ l.A * j.factorial := (Nat.dvd_factorial hn hj).mul_left _
    have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ Nat.mul_pos l.A_pos j.factorial_pos : 0 < n * t)
    rw [h, ← (J j).ζ_pow n t hn ht0, ← hzp n t hn ht0, ← ht, hJ]
  · obtain ⟨j, -, h, -⟩ := hI' l.A l.A_pos 0
    rw [h, hJA]
  · obtain ⟨j, -, h, -⟩ := hI' l.M hM 0
    rw [h, hJM j a ha]
end GlobalTheory.LocM.RootsPrescribe
