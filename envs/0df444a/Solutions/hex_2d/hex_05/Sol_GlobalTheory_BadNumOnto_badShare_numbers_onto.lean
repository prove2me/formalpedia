-- Prove2me | solution 1 for GlobalTheory.BadNumOnto.badShare_numbers_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T13:18:38.433587+00:00
-- url     : https://prove2.me/submissions/c94ff430-7605-456c-909f-bdf665d8078f

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_28.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamPSizesRecord
import Definitions.hex_7c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogDivSqrtLeFourExp
import Definitions.hex_f0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadShareSizeBoundsAlongFamily
import Theorems.hex_b7.hex_68.Thm_GlobalTheory_BadNumOnto_tieAdmG_of_record
import Theorems.hex_2f.hex_bc.Thm_GlobalTheory_BadNumOnto_wg_le_badBound
import Theorems.hex_a2.hex_44.Thm_Formalism_BasicNotions_Scale_ez_le
import Theorems.hex_a9.hex_58.Thm_Formalism_BasicNotions_Scale_ez_pos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b8.hex_e9.Thm_Formalism_LFunctionChainParameters_LErr7_xe
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_22.hex_0f.Thm_Formalism_MainNotions_DIV_Ev_and
import Theorems.hex_ac.hex_92.Thm_Formalism_MainNotions_FamCore_L_ez
import Theorems.hex_3a.hex_6b.Thm_Formalism_MainNotions_FamU_and
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_c8.Thm_Formalism_MainNotions_Pk_EvD_and
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_23.hex_77.Thm_GlobalTheory_BadShare_badBound_numbers
import Theorems.hex_1a.hex_98.Thm_GlobalTheory_BigTop_EvPt_and
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5d.hex_d0.Thm_GlobalTheory_family_eventually_size_bounds
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.ShareOn Formalism.MainNotions.ArithmeticCylinders
open GlobalTheory GlobalTheory.BadNumOnto
open GlobalTheory.BadShare
namespace GlobalTheory.BadNumOnto
theorem _root_.solution : Closed FamHyp fun Fm _ => ∃ x0 : ℝ, ∀ (x : ℝ), Fm.x1 < x → x0 ≤ x → ∀ (ι : Fm.Ix x), 100 ≤ (Fm.D x ι).R.r ∧ TieAdmG (Fm.D x ι) ∧ Real.exp (-((Fm.L x ι).sc.x ^ ((Fm.L x ι).sc.ez / 7))) ≤ 1 / 4 ∧ ∀ k : Fin 2, 2 ^ 12 ≤ (Fm.D x ι).host.g k ∧ 4 * (3 * ((Fm.D x ι).R.f : ℝ) / ((Fm.D x ι).host.g k : ℝ) + 23 * ((Fm.D x ι).R.f : ℝ) * Real.log ((Fm.D x ι).host.g k : ℝ) / Real.sqrt ((Fm.D x ι).host.g k : ℝ) + 2 * ((Fm.D x ι).R.f : ℝ) * ((Fm.D x ι).R.m : ℝ) * (1 / (4 * ((min (Fm.D x ι).host.q (Fm.D x ι).host.d : ℕ) : ℝ)) + (1 + Real.log ((Fm.D x ι).R.r : ℝ)) / (((Fm.D x ι).host.g k : ℝ) - 1)) + ((Fm.D x ι).R.r : ℝ) / 2 * (7 / 8 : ℝ) ^ (Fm.D x ι).R.f + Real.exp (-((Fm.D x ι).R.f : ℝ) / (5 * Real.log ((Fm.D x ι).R.r : ℝ)))) ≤ Real.exp (-((Fm.L x ι).sc.x ^ ((Fm.L x ι).sc.ez / 7))) := by
  refine ⟨1, one_pos, fun eps he he1 => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun Fm _ _ _ => ?_⟩⟩
  obtain ⟨xs, hs⟩ := GlobalTheory.family_eventually_size_bounds eps Fm 5 (by norm_num)
  have hez : 0 < Fm.ez := by
    obtain ⟨i⟩ := Fm.Ix_zero
    rw [← Fm.L_ez 0 i]
    exact (Fm.L 0 i).sc.ez_pos
  have hezle : Fm.ez ≤ eps := by
    obtain ⟨i⟩ := Fm.Ix_zero
    have := (Fm.L 0 i).sc.ez_le
    rwa [Fm.L_ez 0 i, Fm.L_eps 0 i] at this
  obtain ⟨xb, hb⟩ := badBound_numbers Fm.ez 5 hez (hezle.trans he1)
  have he7 : 0 < Fm.ez / 7 := by positivity
  obtain ⟨xe, hxe⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop he7).eventually_ge_atTop (4 : ℝ)).and
      (((tendsto_rpow_atTop he).eventually_ge_atTop (512 : ℝ)).and (Filter.eventually_ge_atTop (1 : ℝ))))
  refine ⟨max (max xs xb) xe, fun x hx1 hx ι => ?_⟩
  have hxs : xs ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxb : xb ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  obtain ⟨h7, h512, hx1'⟩ := hxe x ((le_max_right _ _).trans hx)
  rw [Fm.L_x x ι hx1, Fm.L_ez x ι]
  have hE : Real.exp (-(x ^ (Fm.ez / 7))) ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ Real.exp (x ^ (Fm.ez / 7)) := by
      have := Real.add_one_le_exp (x ^ (Fm.ez / 7)); linarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h1
  have hr100 : 100 ≤ (Fm.D x ι).R.r := (hs x hxs ι 0).2.2.2.2.1
  refine ⟨hr100, tieAdmG_of_record _, hE, fun k => ?_⟩
  obtain ⟨hg, hf2, hf5, hm5, -, hr5, hq⟩ := hs x hxs ι k
  have hg12 : (2 : ℝ) ^ 12 ≤ ((Fm.D x ι).host.g k : ℝ) := by
    refine le_trans ?_ hg
    have := Real.add_one_le_exp (8 * x ^ eps)
    norm_num
    linarith
  refine ⟨by exact_mod_cast hg12, ?_⟩
  have hr100' : (100 : ℝ) ≤ ((Fm.D x ι).R.r : ℝ) := by exact_mod_cast hr100
  have hepsC : x ^ Fm.ez ≤ x ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
  have hgz : Real.exp (8 * x ^ Fm.ez) ≤ ((Fm.D x ι).host.g k : ℝ) := by
    refine le_trans (Real.exp_le_exp.2 ?_) hg
    have := Real.rpow_le_rpow_of_exponent_le hx1' hezle
    linarith
  obtain ⟨-, hbb0, hbb⟩ := hb x hxb ((Fm.D x ι).host.g k) ((Fm.D x ι).R.f) ((Fm.D x ι).R.m)
    (max ((Fm.D x ι).R.r : ℝ) (x ^ Fm.ez)) ((min (Fm.D x ι).host.q (Fm.D x ι).host.d : ℕ) : ℝ) hgz
    (by rw [Real.rpow_two]; exact hf2) hf5 (Nat.cast_nonneg _) hm5 (le_max_right _ _) (max_le hr5 hepsC) hq
  have hW := wg_le_badBound ((Fm.D x ι).host.g k) ((Fm.D x ι).R.m)
    (max ((Fm.D x ι).R.r : ℝ) (x ^ Fm.ez)) ((min (Fm.D x ι).host.q (Fm.D x ι).host.d : ℕ) : ℝ) ((Fm.D x ι).R.f)
    ((Fm.D x ι).R.r) (by linarith) (Nat.cast_nonneg _) hr100' (le_max_left _ _)
  linarith
end GlobalTheory.BadNumOnto
