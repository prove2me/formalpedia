-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_proof_efe037d12f45
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:45:28.653376+00:00
-- url     : https://prove2.me/submissions/cc9a09a1-2b96-4df9-b0e6-3acebadc944b

import Mathlib
import Definitions.hex_3c.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_56.hex_09.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartA
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_bd.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDenNotMem
import Theorems.hex_6f.hex_07.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_prod_segrePoly_update_aebb4ff30757
import Theorems.hex_58.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_eval_projForm_9beff37029eb
import Theorems.hex_91.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_segreConeMap_projForm_6d5daeba56e1
import Theorems.hex_c5.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_ringKrullDim_ker_segreConeMap_226e5b2b5ff0
import Theorems.hex_f3.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_exists_prime_cut_f79f846146ab
import Theorems.hex_b0.hex_19.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_exists_ne_zero_mem_zeroLocus_193102df87c8
import Theorems.hex_c8.hex_07.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_mem_mcPts_update_bfb447af2f14

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Algebra ReciprocityTheory.ChartRestriction.G.Geo
open PtsChartDenNotMem
namespace GroundTheory.Heights₂.Heights
namespace PtsChartDenNotMem
theorem _root_.solution (h : PtsChartDim.Statement) : PtsChartDenNotMem.Statement := by
  classical
  intro K _ _ ι _ P e i Ψ hP hΨ J hJ hmem
  have : J.IsPrime := hJ.1.1
  have hIJ := hJ.1.2
  have h1 : ∀ k, (X (PtsSegreChart.coordEquiv ⟨k, i k⟩) - 1 :
      MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ) ∈ J :=
    fun k => hIJ (Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩))
  have hJP : ∀ f ∈ P, rename PtsSegreChart.coordEquiv (map (Int.castRingHom ℂ) f) ∈ J :=
    fun f hf => hIJ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))
  have hdD := h K ι P e i hP J hJ
  have : (RingHom.ker (segreConeMap (K := K) (ι := ι) J)).IsPrime := RingHom.ker_isPrime _
  have hdim := ringKrullDim_ker_segreConeMap J i h1 e hdD
  have hmem' : PtsSegreChart.projPoly Ψ 0 ∈ J := hmem
  have hℓ0 : projForm Ψ 0 ∈ RingHom.ker (segreConeMap (K := K) (ι := ι) J) := by
    rw [RingHom.mem_ker, segreConeMap_projForm, Ideal.Quotient.eq_zero_iff_mem.2 hmem', map_zero, mul_zero]

  let M : Ideal (MvPolynomial ((k : K) → ι k) ℂ) := RingHom.ker (eval (0 : ((k : K) → ι k) → ℂ))
  have : M.IsPrime := RingHom.ker_isPrime _
  have hSM : RingHom.ker (segreConeMap (K := K) (ι := ι) J) ≤ M := by
    intro f hf
    have hε : ∀ g, aeval (fun _ : Unit => (0 : MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J))
        (segreConeMap J g) = algebraMap ℂ _ (eval 0 g) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c => simp [segreConeMap]
      | add f g hf hg => simp only [map_add, hf, hg]
      | mul_X f a _ => simp [map_mul, segreConeMap]
    have := hε f
    rw [RingHom.mem_ker.1 hf, map_zero] at this
    exact (map_eq_zero_iff _ (algebraMap ℂ _).injective).1 this.symm
  have hℓM : ∀ r, projForm Ψ r ∈ M := fun r =>
    RingHom.mem_ker.2 (by rw [eval_projForm, map_zero, Pi.zero_apply])
  obtain ⟨W, hW, hSW, hℓW, t, ht, h1t⟩ := exists_prime_cut M 1 e (fun j => projForm Ψ j.succ)
    (RingHom.ker (segreConeMap (K := K) (ι := ι) J)) (e + 1) inferInstance hSM (fun j => hℓM _) hdim (by omega)
  have : W.IsPrime := hW
  obtain ⟨w, hwW, hw0⟩ := exists_ne_zero_mem_zeroLocus W (by rw [ht]; exact_mod_cast h1t)
  have hwW' : ∀ f ∈ W, eval w f = 0 := fun f hf => by
    simpa using (mem_zeroLocus_iff.1 hwW) f hf
  have hwS : ∀ f ∈ RingHom.ker (segreConeMap (K := K) (ι := ι) J), eval w f = 0 :=
    fun f hf => hwW' f (hSW hf)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hw0
  have hy := mem_mcPts_update P hP.2.1.2.1 J hJP w hwS a ha
  apply hΨ _ hy
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card K = c + 1 := by
    have : Nonempty K := hP.1
    exact ⟨Fintype.card K - 1, by have := Fintype.card_pos (α := K); omega⟩
  have hseg : segre (fun q : Σ k, ι k => w (Function.update a q.1 q.2)) = (w a) ^ c • w := by
    funext b
    have hrel : X b * X a ^ c - ∏ k, X (Function.update a k (b k)) ∈
        RingHom.ker (segreConeMap (K := K) (ι := ι) J) := by
      have hprod := prod_segrePoly_update a b
      rw [hc, Nat.add_sub_cancel] at hprod
      rw [RingHom.mem_ker, map_sub, map_mul, map_pow, map_prod]
      simp only [segreConeMap, aeval_X]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hc, ← map_prod C,
        ← map_prod (Ideal.Quotient.mk J), hprod]
      simp only [map_mul, map_pow]
      ring
    have := hwS _ hrel
    simp only [map_sub, map_mul, map_pow, map_prod, eval_X] at this
    simp only [segre, Pi.smul_apply, smul_eq_mul]
    rw [sub_eq_zero] at this
    rw [← this, mul_comm]
  have hΨw : Ψ w = 0 := by
    funext r
    rw [Pi.zero_apply, ← eval_projForm]
    induction r using Fin.cases with
    | zero => exact hwS _ hℓ0
    | succ j => exact hwW' _ (hℓW j)
  rw [hseg, map_smul, hΨw, smul_zero]
end PtsChartDenNotMem
end GroundTheory.Heights₂.Heights
