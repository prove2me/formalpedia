-- Prove2me | solution 1 for GlobalTheory.SplitLagrF.prof_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:37:38.011575+00:00
-- url     : https://prove2.me/submissions/58efa52b-886b-4374-9858-4ac0f453b42e

import Mathlib
import Definitions.hex_e9.hex_8d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SmulMemConjHalf
import Definitions.hex_b5.hex_ea.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsCompactOfFinite
import Definitions.hex_88.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierUniquenessOfOpenSubgroup
import Definitions.hex_90.hex_55.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_IntegralCompAddEquiv
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_04.hex_d5.Thm_GlobalTheory_SplitInvFormF_exists_nsmul_fix
import Theorems.hex_4c.hex_67.Thm_GlobalTheory_SplitLagrF_exists_compact_ann
import Theorems.hex_7c.hex_72.Thm_GlobalTheory_SplitLagrF_mul_mem_conjHalf
import Theorems.hex_72.hex_23.Thm_GlobalTheory_SplitLagrF_prof_heis_lift
import Theorems.hex_d1.hex_f6.Thm_GlobalTheory_SplitLagrF_smul_mem_conjHalf
import Theorems.hex_36.hex_fd.Thm_GlobalTheory_SplitVacF_isSplitIdemF_conj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.SplitLagrF
open GlobalTheory.SplitInvFormF GlobalTheory.WeilSchrodinger.DblTargetF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}
variable {B : Base F E}
namespace GlobalTheory.SplitLagrF
theorem _root_.solution (hB : B.IsGood σ) (hS : IsHermND σ JS) (hT : IsHermND σ JT) (hξ : ξ₀ ≠ 0) (hσξ : σ ξ₀ = -ξ₀)
    {ν : Measure (WOF F E nS nT)} {𝓕 : Set (WOF F E nS nT)} (hν : ν.IsAddHaarMeasure)
    (h𝓕 : IsAddFundamentalDomain (ratLF F E nS nT) 𝓕 ν) {e : AEF F E} (he : IsSplitIdemF σ e)
    {f : WOF F E nS (nT + nT) → ℂ} (hf : IsThetaFunOF σ JS (dblG JT) ξ₀ B.ψ f) :
    ∃ K : Set (conjHalf σ e nS nT), IsCompact K ∧
      ∀ t : conjHalf σ e nS nT, t ∉ K → prof σ JS JT ξ₀ B.ψ ν 𝓕 f t = 0 := by
  obtain ⟨K, hK, hKs⟩ := exists_compact_ann (JS := JS) hB hS hT hξ hσξ he
    (fun g => heisOF σ JS (dblG JT) ξ₀ B.ψ (dC F E nT * ((-hlf F E) • g : WOF F E nS nT)) f = f) (fun g hg => by
      obtain ⟨k, hk, h⟩ := exists_nsmul_fix (GlobalTheory.SplitVacF.isSplitIdemF_conj he)
        (mul_mem_conjHalf (dC F E nT) (smul_mem_conjHalf (-hlf F E) hg)) hf
      refine ⟨k, hk, ?_⟩
      rwa [smul_comm, Matrix.mul_smul])
  refine ⟨K, hK, fun t ht => ?_⟩
  by_contra hne
  refine ht (hKs t fun g hg => ?_)
  have h := prof_heis_lift hB hS hT hξ hσξ hν h𝓕 hf g t
  rw [hg] at h
  exact (mul_eq_right₀ hne).1 h.symm
end GlobalTheory.SplitLagrF
