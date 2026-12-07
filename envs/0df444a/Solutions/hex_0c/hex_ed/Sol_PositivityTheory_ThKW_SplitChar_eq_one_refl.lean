-- Prove2me | solution 1 for PositivityTheory.ThKW.SplitChar.eq_one_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:15:02.895722+00:00
-- url     : https://prove2.me/submissions/273c237c-1f66-4bf9-bf06-635df7497292

import Mathlib
import Definitions.hex_71.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsSplitAt
import Definitions.hex_8d.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsAlt
import Definitions.hex_22.hex_00.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_DoubledTargetWeilTransportRestrictFirstFactorImp
import Definitions.hex_e3.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_UnitaryCharEqOneOfTrivialRationalSplitPlace
import Theorems.hex_0d.hex_80.Thm_PositivityTheory_ThKW_SplitChar_eq_one_of_idem
import Theorems.hex_3f.hex_9d.Thm_PositivityTheory_ThKW_SplitChar_c_ne_one
import Theorems.hex_a4.hex_b7.Thm_PositivityTheory_ThKW_SplitChar_rfA_mem
import Theorems.hex_66.hex_4e.Thm_PositivityTheory_ThKW_SplitChar_cutA_rfA
import Theorems.hex_b5.hex_71.Thm_PositivityTheory_ThKW_SplitChar_tendsto_rfA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_0b.hex_be.Thm_GlobalTheory_IdemModTwo_cA_fj
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_08.hex_3a.Thm_GlobalTheory_SplitCharTrivial_cutA_mul
import Theorems.hex_94.hex_0b.Thm_GlobalTheory_SplitCharTrivial_cutA_rfA
import Theorems.hex_d0.hex_34.Thm_GlobalTheory_SplitCharTrivial_cut_rf
import Theorems.hex_0d.hex_0c.Thm_GlobalTheory_SplitCharTrivial_cut_val
import Theorems.hex_49.hex_33.Thm_GlobalTheory_SplitCharTrivial_eq_one_of_idem
import Theorems.hex_8f.hex_df.Thm_GlobalTheory_SplitCharTrivial_exists_seq
import Theorems.hex_aa.hex_1b.Thm_GlobalTheory_SplitCharTrivial_map_cut
import Theorems.hex_b7.hex_de.Thm_GlobalTheory_SplitCharTrivial_map_sub_one
import Theorems.hex_50.hex_f6.Thm_GlobalTheory_SplitCharTrivial_mt_cutA
import Theorems.hex_3a.hex_f6.Thm_GlobalTheory_SplitCharTrivial_rfA_mem
import Theorems.hex_35.hex_54.Thm_GlobalTheory_SplitCharTrivial_tendsto_UJ
import Theorems.hex_6c.hex_4a.Thm_GlobalTheory_SplitCharTrivial_tendsto_rf
import Theorems.hex_7c.hex_19.Thm_GlobalTheory_SplitCharTrivial_tendsto_rfA
import Theorems.hex_80.hex_c5.Thm_GlobalTheory_SplitCharTrivial_tendsto_scal
import Theorems.hex_f3.hex_ff.Thm_GlobalTheory_SplitDetCharF_sig_invol
import Theorems.hex_b9.hex_cc.Thm_GlobalTheory_SplitDetChar_cut_val
import Theorems.hex_dc.hex_fd.Thm_PositivityTheory_ThKW_SplitChar_cutA_mul
import Theorems.hex_e5.hex_93.Thm_PositivityTheory_ThKW_SplitChar_mt_cutA
import Theorems.hex_98.hex_97.Thm_PositivityTheory_ThKW_SplitChar_tendsto_scal
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SplitChar
open Filter Topology
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open GlobalTheory.UnRep GlobalTheory.SplitIdem
open GlobalTheory.SplitCharTrivial (cut cutH cut_val cT_add cT_smul rf tendsto_UJ tendsto_rf norm_cut cut_rf exists_seq map_sub_one map_cut)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} {c : E ≃ₐ[F] E} {J : Matrix (Fin n) (Fin n) E}
local notation "σ" => (c : E →ₐ[F] E)
variable {P : Matrix (Fin n) (Fin n) E} (hP : P * P = P) (hJ : Formalism.UG.cT ((c : E →ₐ[F] E) : E →+* E) P * J = J * P)
namespace PositivityTheory.ThKW.SplitChar
theorem _root_.solution (hcm : IsCMExt F E σ) {ν : GAF σ J →* Circle} (hν : Continuous ν) (hq : ∀ γ ∈ GQF σ J, ν γ = 1)
    (hs : ∀ e, IsSplitIdemF σ e → ∀ g, SuppAtF σ e J g → ν g = 1) {u : E} (hu : u * c u = 1) :
    ν (pInf σ J (rfA hP hJ _ (norm_incA hu))) = 1 := by
  obtain ⟨w, e, hw, he, t1, t2⟩ := exists_seq c (GlobalTheory.SplitDetCharF.sig_invol hcm) (c_ne_one hcm) u hu
  have hε : ∀ k, fj E (e k) * fj E (e k) = fj E (e k) := fun k => by rw [← map_mul, (he k).1]
  have hε' : ∀ k, (1 - fj E (e k)) * (1 - fj E (e k)) = 1 - fj E (e k) := fun k => by linear_combination hε k
  have hσ' : ∀ k, cAF σ (1 - fj E (e k)) = 1 - fj E (e k) := fun k => by rw [map_sub, map_one, cA_fj]
  have n1 := fun k => norm_cut (cAF σ) _ (hε' k) (hσ' k) _ (norm_incA (hw k))
  have h1 : ∀ k, ν (rfA hP hJ _ (n1 k)) = 1 := fun k => by
    have a1 := hq _ (rfA_mem hP hJ (hw k))
    rw [← cutA_mul _ (hε k) (cA_fj _ _) (hε' k) (hσ' k) (rfA _ _ _ _), map_mul,
      eq_one_of_idem hcm hs (e k) (he k).1 (he k).2.1 (he k).2.2 _
        (by rw [mt_cutA, add_sub_cancel_left, smul_smul, hε]), one_mul, cutA_rfA] at a1
    exact a1
  have t : Tendsto (fun k => 1 + (1 - fj E (e k)) * (incAF F E (w k) - 1)) atTop
      (𝓝 (1 + (1 - fj E 1) * (incAF F E u - 1))) := tendsto_scal t1 t2
  have t' := (hν.tendsto _).comp
    (tendsto_rfA hP hJ n1 (norm_cut (cAF σ) _ idem_inf conj_inf _ (norm_incA hu)) t)
  rw [pInf, cutA_rfA]
  exact tendsto_nhds_unique t' (tendsto_const_nhds.congr fun k => (h1 k).symm)
end PositivityTheory.ThKW.SplitChar
