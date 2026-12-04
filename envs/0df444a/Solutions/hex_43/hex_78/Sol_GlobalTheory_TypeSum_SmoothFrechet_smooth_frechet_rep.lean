-- Prove2me | solution 1 for GlobalTheory.TypeSum.SmoothFrechet.smooth_frechet_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:06:37.151723+00:00
-- url     : https://prove2.me/submissions/4ab523d5-844e-4ec3-ab5e-cfe8c09390c8

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalLog
import Definitions.hex_02.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowthStatement
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Theorems.hex_44.hex_49.Thm_GlobalTheory_TypeSum_SmoothFrechet_act_one
import Theorems.hex_e3.hex_6d.Thm_GlobalTheory_TypeSum_SmoothFrechet_act_mul
import Theorems.hex_d6.hex_55.Thm_GlobalTheory_TypeSum_SmoothFrechet_exists_frame
import Theorems.hex_f4.hex_7d.Thm_GlobalTheory_TypeSum_SmoothFrechet_continuous_sn
import Theorems.hex_cb.hex_d8.Thm_GlobalTheory_TypeSum_SmoothFrechet_withSeminorms_sn
import Theorems.hex_25.hex_a5.Thm_GlobalTheory_TypeSum_SmoothFrechet_sn_act_le
import Theorems.hex_0f.hex_54.Thm_GlobalTheory_TypeSum_SmoothFrechet_piOp_eq
import Theorems.hex_35.hex_78.Thm_GlobalTheory_TypeSum_SmoothFrechet_dpiOp_eq
import Theorems.hex_aa.hex_6c.Thm_GlobalTheory_TypeSum_SmoothFrechet_continuousOn_piOp
import Theorems.hex_ae.hex_b2.Thm_GlobalTheory_TypeSum_SmoothFrechet_hasDRep_piOp
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_84.hex_c1.Thm_GlobalTheory_T_isClosed_derivativeFamilies_moderateGrowth
import Theorems.hex_e2.hex_8d.Thm_GlobalTheory_TypeSum_mul_mem_UJ
import Theorems.hex_45.hex_ac.Thm_GlobalTheory_TypeSum_one_mem_UJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : Mx n → (E →L[ℂ] E)}
variable {d : ℕ}
variable {b : Fin d → lie (Jm ε)} {φ : Fin d → (Mx n →ₗ[ℝ] ℝ)}
namespace GlobalTheory.TypeSum.SmoothFrechet
theorem _root_.solution (n : ℕ) (ε : Fin n → Bool) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (ρ : Mx n → (E →L[ℂ] E)) (h : ModRep ε ρ) :
    IsClosed (Fam ε ρ : Set (List (lie (Jm ε)) → E)) ∧
      ∃ (p : ℕ → Seminorm ℂ (Fam ε ρ)) (π dπ : Mx n → (Fam ε ρ →L[ℂ] Fam ε ρ)), IsSmoothModRep ε p π dπ ∧
        (∀ (g : Mx n) (hg : g ∈ UJset ε) (v : Fam ε ρ) (l : List (lie (Jm ε))),
          (π g v).1 l = ρ g (v.1 (l.map (adInv hg)))) ∧
        (∀ (X : lie (Jm ε)) (v : Fam ε ρ) (l : List (lie (Jm ε))), (dπ (X : Mx n) v).1 l = v.1 (l ++ [X])) ∧
        ∀ v : Fam ε ρ, ‖v.1 []‖ ≤ p 0 v := by
  obtain ⟨d, b, φ, hb⟩ := exists_frame ε
  refine ⟨GlobalTheory.T.isClosed_derivativeFamilies_moderateGrowth n ε E ρ h, sn ρ b, piOp h, dpiOp ε ρ, ⟨withSeminorms_sn hb, ?_, fun a ha c hc => ?_,
    continuousOn_piOp h, fun X hX v => ?_, fun k => ?_⟩, fun g hg v l => by rw [piOp_eq h hg]; rfl,
    fun X v l => by rw [dpiOp_eq]; rfl, fun v => le_rfl⟩
  · exact ContinuousLinearMap.ext fun v => by rw [piOp_eq h (one_mem_UJ ε), act_one h _ rfl]; rfl
  · exact ContinuousLinearMap.ext fun v => by
      rw [piOp_eq h ha, piOp_eq h hc, piOp_eq h (mul_mem_UJ ha hc)]
      exact act_mul h _ _ _ rfl v
  · rw [dpiOp_eq ⟨X, hX⟩]
    exact hasDRep_piOp h ⟨X, hX⟩ v
  · obtain ⟨C, N, hC, h1⟩ := sn_act_le h hb k
    lift C to NNReal using hC
    refine ⟨C • sn ρ b k, N, (continuous_sn b k).const_smul C, fun g hg v => ?_⟩
    rw [piOp_eq h hg]
    refine (h1 g hg v).trans_eq ?_
    show _ = _ * ((C : ℝ) * _)
    ring
end GlobalTheory.TypeSum.SmoothFrechet
