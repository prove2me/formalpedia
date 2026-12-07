-- Prove2me | solution 1 for GlobalTheory.FixGen.fix_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:02.597135+00:00
-- url     : https://prove2.me/submissions/8e93bf3b-a1b6-4a22-98e8-e3a90bd38adb

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_9b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeOddMapLe
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerUpperFixedPart
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLinePolynomialKFixedStatement
import Definitions.hex_e1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeKFixedReductionStatement
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedFockDegreeSpan
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_c1.hex_e5.Thm_GlobalTheory_FockParity_exists_parity_op
import Theorems.hex_99.hex_b7.Thm_GlobalTheory_GaussLine_gauss_eq_smul
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_25.hex_00.Thm_GlobalTheory_IsSaturatedSubmodule_smul_mem_iff
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_f2.hex_6d.Thm_GlobalTheory_RealLift_actsLaws
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.FixGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.FixGen
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
      ∀ j : ℕ, ∀ f ∈ fockDeg G.M B.ψ B.emb (fixDeg B G.M om + 2 * j + 1), IsKFix B om f →
        f ∈ fockDeg G.M B.ψ B.emb (fixDeg B G.M om + 2 * j) := by
  intro _ F E _ _ _ _ _ σ B a a' G X om om' R Rf hM j f hf hfk
  obtain ⟨k, hk, A, hA, c, hc⟩ := GlobalTheory.FockParity.exists_parity_op hM.triple.base.std hM.triple.weil B.emb
    (GlobalTheory.GaussLine.gauss_eq_smul B G X om om' hM.triple)
  have hL := GlobalTheory.RealLift.actsLaws F (Fin a × Fin (a + a'))
  have hfix : ∀ g, IsKFix B om g → A g = g := fun g hg => ((hL g g (A g)).2.2.2.1 _ (hg k hk) (hA g)).symm
  have hp : ∀ m, ∀ g ∈ fockDeg G.M B.ψ B.emb m, IsKFix B om g →
      (1 - c * (-1) ^ m) • g ∈ GlobalTheory.FockParity.fockLt G.M B.ψ B.emb m := by
    intro m g hg hgk
    have h := hc m g hg
    rw [hfix g hgk] at h
    rwa [sub_smul, one_smul]
  by_cases hne : {m | ∃ f ∈ fockDeg G.M B.ψ B.emb m, f ≠ 0 ∧ IsKFix B om f}.Nonempty
  · obtain ⟨g, hg, hg0, hgk⟩ : ∃ g ∈ fockDeg G.M B.ψ B.emb (fixDeg B G.M om), g ≠ 0 ∧ IsKFix B om g :=
      Nat.sInf_mem hne
    have hone : c * (-1) ^ fixDeg B G.M om = 1 := by
      by_contra hc1
      have hne1 : (1 - c * (-1) ^ fixDeg B G.M om : ℂ) ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
      have h2 : g ∈ GlobalTheory.FockParity.fockLt G.M B.ψ B.emb (fixDeg B G.M om) :=
        (Submodule.smul_mem_iff _ hne1).1 (hp _ g hg hgk)
      rcases hd : fixDeg B G.M om with _ | m'
      · rw [hd] at h2
        exact hg0 ((Submodule.mem_bot ℂ).1 h2)
      · rw [hd] at h2
        exact Nat.notMem_of_lt_sInf (s := {m | ∃ f ∈ fockDeg G.M B.ψ B.emb m, f ≠ 0 ∧ IsKFix B om f})
          (show m' < fixDeg B G.M om by omega) ⟨g, h2, hg0, hgk⟩
    have h2 := hp _ f hf hfk
    have e : (1 - c * (-1) ^ (fixDeg B G.M om + 2 * j + 1) : ℂ) = 2 := by
      rw [pow_succ, pow_add, pow_mul, ← mul_assoc, ← mul_assoc, hone]
      norm_num
    rw [e] at h2
    exact (Submodule.smul_mem_iff _ two_ne_zero).1 h2
  · by_cases hf0 : f = 0
    · rw [hf0]
      exact zero_mem _
    · exact absurd ⟨_, f, hf, hf0, hfk⟩ hne
end GlobalTheory.FixGen
