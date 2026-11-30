-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_prinOp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:13:16.716874+00:00
-- url     : https://prove2.me/submissions/3a1a7bbc-28b9-4bb5-ae6a-a4feda95a1bb

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Theorems.hex_3f.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_iteratedLineDerivOpCLM_congr
import Theorems.hex_18.hex_94.Thm_GroundTheory_Automorphic_Sobolev_prod_inner_mdir_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {m : ℕ} (S : Finset (Fin n → ℕ)) (hS : ∀ α ∈ S, mabs α = m)
    (c : (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ (k : ℕ) (a' : Fin k → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
      (w' : Fin k → Fin m → EuclideanSpace ℝ (Fin n)),
      prinOp a' w' = ∑ α ∈ S, smulLeftCLM ℂ (c α : EuclideanSpace ℝ (Fin n) → ℂ) ∘L
        iteratedLineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) (mdir α ∘ Fin.rev) ∧
      ∀ (y ξ : EuclideanSpace ℝ (Fin n)), prinSymb (fun i ↦ a' i y) w' ξ =
        ∑ α ∈ S, c α y * (mpow α ξ : ℂ) := by
  classical
  set e := S.equivFin
  have hm : ∀ i : Fin S.card, mabs (e.symm i).1 = m := fun i ↦ hS _ (e.symm i).2
  refine ⟨S.card, fun i ↦ c (e.symm i).1,
    fun i ↦ (mdir (e.symm i).1 ∘ Fin.rev) ∘ Fin.cast (hm i).symm, ?_, fun y ξ ↦ ?_⟩
  · rw [prinOp]
    simp_rw [iteratedLineDerivOpCLM_congr]
    rw [← Finset.sum_coe_sort S]
    exact e.symm.sum_comp (fun x : S ↦ smulLeftCLM ℂ (c x.1 : EuclideanSpace ℝ (Fin n) → ℂ) ∘L
      iteratedLineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) (mdir x.1 ∘ Fin.rev))
  · rw [prinSymb, ← Finset.sum_coe_sort S]
    refine (e.symm.sum_comp (fun x : S ↦ c x.1 y * (mpow x.1 ξ : ℂ))).symm ▸ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← prod_inner_mdir_rev, Complex.ofReal_prod]
    exact (Fintype.prod_equiv (finCongr (hm i).symm) _ _ fun j ↦ rfl)
end GroundTheory.Automorphic.Sobolev
