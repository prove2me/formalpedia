-- Prove2me | solution 1 for GlobalTheory.FockParity.map_fockDeg_odd_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:03.217291+00:00
-- url     : https://prove2.me/submissions/ea7ef18a-1edc-44fb-b6d6-9fa7ddfe43ad

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_fc.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExist
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuaTripleProportionalToNonzero
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFock
import Definitions.hex_9b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeOddMapLe
import Theorems.hex_c1.hex_e5.Thm_GlobalTheory_FockParity_exists_parity_op
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_99.hex_b7.Thm_GlobalTheory_GaussLine_gauss_eq_smul
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_IndLine_fockDeg_le_pol
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_25.hex_00.Thm_GlobalTheory_IsSaturatedSubmodule_smul_mem_iff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FockParity
open GlobalTheory.RealLift GlobalTheory.FockCompactW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.FockParity
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
      ∀ j : ℕ, (fockDeg G.M B.ψ B.emb (lowDegInf B G.M R.p + 2 * j + 1)).map R.p ≤
        (fockDeg G.M B.ψ B.emb (lowDegInf B G.M R.p + 2 * j)).map R.p := by
  intro _ F E _ _ _ _ _ σ B a a' G X om om' R Rf hM j
  obtain ⟨k, hk, A, hA, c, hc⟩ := exists_parity_op hM.triple.base.std hM.triple.weil B.emb
    (GlobalTheory.GaussLine.gauss_eq_smul B G X om om' hM.triple)
  have hp : ∀ m, ∀ f ∈ fockDeg G.M B.ψ B.emb m,
      (1 - c * (-1) ^ m) • R.p f ∈ (fockLt G.M B.ψ B.emb m).map R.p := by
    intro m f hf
    refine ⟨_, hc m f hf, ?_⟩
    rw [map_sub, map_smul, hM.real.quot.cpt k hk f (fockDeg_le_pol _ _ _ _ hf) _ (hA f), sub_smul, one_smul]
  rintro _ ⟨f, hf, rfl⟩
  by_cases hf0 : R.p f = 0
  · rw [hf0]
    exact zero_mem _
  have hne : {m | ∃ f ∈ fockDeg G.M B.ψ B.emb m, R.p f ≠ 0}.Nonempty := ⟨_, f, hf, hf0⟩
  obtain ⟨g, hg, hpg⟩ : ∃ g ∈ fockDeg G.M B.ψ B.emb (lowDegInf B G.M R.p), R.p g ≠ 0 := Nat.sInf_mem hne
  have hlow : ∀ m, m ≤ lowDegInf B G.M R.p → ∀ φ ∈ fockLt G.M B.ψ B.emb m, R.p φ = 0 := by
    intro m hm φ hφ
    cases m with
    | zero => rw [(Submodule.mem_bot ℂ).1 hφ, map_zero]
    | succ m =>
      by_contra h
      exact Nat.notMem_of_lt_sInf (s := {m | ∃ f ∈ fockDeg G.M B.ψ B.emb m, R.p f ≠ 0}) (Nat.lt_of_succ_le hm) ⟨φ, hφ, h⟩
  have hone : c * (-1) ^ lowDegInf B G.M R.p = 1 := by
    obtain ⟨φ, hφ, e⟩ := hp _ g hg
    rw [hlow _ le_rfl φ hφ] at e
    exact (sub_eq_zero.1 ((smul_eq_zero.1 e.symm).resolve_right hpg)).symm
  have h2 := hp _ f hf
  have e : (1 - c * (-1) ^ (lowDegInf B G.M R.p + 2 * j + 1) : ℂ) = 2 := by
    rw [pow_succ, pow_add, pow_mul, ← mul_assoc, ← mul_assoc, hone]
    norm_num
  rw [e] at h2
  exact (Submodule.smul_mem_iff _ two_ne_zero).1 h2
end GlobalTheory.FockParity
