-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SiegelArch.iwasawa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:31:21.28278+00:00
-- url     : https://prove2.me/submissions/d249f9ad-d110-48fd-b751-4a05a6923427

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_8b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdaptedMajorant
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqDiagonalOfUpperTriangularOfUnitary
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Theorems.hex_c4.hex_80.Thm_GlobalTheory_CompanionTheory_SiegelArch_arch_unitary
import Theorems.hex_6b.hex_95.Thm_GlobalTheory_CompanionTheory_SiegelArch_exists_lift
import Theorems.hex_ac.hex_43.Thm_GlobalTheory_CompanionTheory_SiegelArch_archMat_injective
import Theorems.hex_a5.hex_e3.Thm_GlobalTheory_CompanionTheory_SiegelArch_mem_minPar_of
import Theorems.hex_c9.hex_ad.Thm_GlobalTheory_CompanionTheory_SiegelArch_ofInf_mem_infPts
import Theorems.hex_79.hex_89.Thm_GlobalTheory_CompanionTheory_SiegelArch_projArch_ofInf_embArchPi
import Theorems.hex_26.hex_65.Thm_GlobalTheory_CompanionTheory_SiegelArch_proj_ofInf_eq
import Theorems.hex_38.hex_02.Thm_Formalism_FourierDecayAlt_P_A5x2_exists_lift
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b0.hex_86.Thm_GlobalTheory_AdelicU_mem_infPts_iff_forall
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelArch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} {w : InfinitePlace F}
namespace GlobalTheory.CompanionTheory.SiegelArch
theorem _root_.solution (hcm : IsCMExt F E σ) (hdet : J.det ≠ 0) (τ : ∀ w : InfinitePlace F, EmbOver E w)
    {P : InfinitePlace F → Matrix (Fin n) (Fin n) ℂ} {Q : Matrix (Fin r) (Fin n) E} {X : Matrix (Fin n) (Fin r) E}
    (hQ : Q * X = 1)
    (hiwa : ∀ w, ∀ g : Matrix (Fin n) (Fin n) ℂ, gᴴ * J.map (τ w).1 * g = J.map (τ w).1 →
      ∃ p k : Matrix (Fin n) (Fin n) ℂ, pᴴ * J.map (τ w).1 * p = J.map (τ w).1 ∧
        kᴴ * J.map (τ w).1 * k = J.map (τ w).1 ∧ kᴴ * P w * k = P w ∧ g = p * k ∧
        ∃ B : Matrix (Fin r) (Fin r) ℂ, B.BlockTriangular id ∧ p * X.map (τ w).1 = X.map (τ w).1 * B) :
    ∀ g ∈ infPts σ J, ∃ p ∈ minPar σ J X, p ∈ infPts σ J ∧ ∃ k ∈ kInf σ J τ P, g = p * k := by
  intro g hg
  choose p k hp hk hkP hgpk hB using fun w => hiwa w _ (arch_unitary J hcm (τ w) (projArch σ J w g))
  choose y hy using fun w => exists_lift J hcm hdet (τ w) (hp w)
  choose z hz using fun w => exists_lift J hcm hdet (τ w) (hk w)
  have hfin := mem_infPts_iff_forall.1 hg
  refine ⟨ofInf σ J (embArchPi σ J y), ?_, ofInf_mem_infPts J _, ofInf σ J (embArchPi σ J z), ?_, ?_⟩
  · refine mem_minPar_of J hcm τ (ofInf_mem_infPts J _) hQ fun w => ?_
    obtain ⟨B, ht, he⟩ := hB w
    refine ⟨B, ht, ?_⟩
    rw [projArch_ofInf_embArchPi, hy]
    exact he
  · refine ⟨z, fun w _ => ?_, rfl⟩
    change (archMat σ J (τ w) (z w))ᴴ * P w * archMat σ J (τ w) (z w) = P w
    rw [hz]
    exact hkP w
  · refine GAd_ext σ J (fun w => ?_) fun v => ?_
    · refine archMat_injective J hcm (τ w) ?_
      rw [map_mul, map_mul, projArch_ofInf_embArchPi, projArch_ofInf_embArchPi, hy, hz]
      exact hgpk w
    · rw [map_mul, proj_ofInf_eq, proj_ofInf_eq, mul_one]
      exact hfin v
end GlobalTheory.CompanionTheory.SiegelArch
