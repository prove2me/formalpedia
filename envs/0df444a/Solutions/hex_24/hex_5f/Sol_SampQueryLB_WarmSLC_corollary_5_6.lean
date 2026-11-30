-- Prove2me | solution 1 for SampQueryLB.WarmSLC.corollary_5_6
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-27T17:06:53.808823+00:00
-- url     : https://prove2.me/submissions/3472e5a1-0564-4a9f-93a7-e3cd0eaef103

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
import Definitions.hex_f2.hex_e5.Def_SampQueryLB_WarmSLC_Measurement
import Theorems.hex_53.hex_c3.Thm_SampQueryLB_WarmSLC_theorem_3
import Theorems.hex_79.hex_43.Thm_SampQueryLB_WarmSLC_lemma_5_8

/-!
This file is assembled from the modules
  P2M.SampQueryLB.Cor56
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.SampQueryLB.Cor56 ====================

section

/-!
# Corollary 5.6: decoupling of separated query groups

Zhou, Suzuki, arXiv:2611.05813, Corollary 5.6 (p. 42), proved from Theorem 3 (Gaussian
decoupling) and Lemma 5.8 (locality of the measurements of earlier fields), as on p. 43–44: the
spans `L`, `F` of the local and far measurement vectors lie in the observation spaces `O_A`, `O_B`
of the local and far points, so `‖P_L P_F‖ ≤ ‖P_{O_A} P_{O_B}‖ ≤ ρ`.
-/

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

noncomputable section

/-- Passing to subspaces does not increase the norm of a product of two orthogonal projections. -/
lemma norm_starProjection_comp_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L U F V : Submodule ℝ E} (hLU : L ≤ U) (hFV : F ≤ V) :
    ‖L.starProjection ∘L F.starProjection‖ ≤ ‖U.starProjection ∘L V.starProjection‖ := by
  have h1 : L.starProjection ∘L U.starProjection = L.starProjection :=
    Submodule.starProjection_comp_starProjection_of_le hLU
  have h2 : V.starProjection ∘L F.starProjection = F.starProjection :=
    ContinuousLinearMap.ext fun x =>
      Submodule.starProjection_eq_self_iff.2 (hFV (Submodule.starProjection_apply_mem F x))
  have h3 : L.starProjection ∘L F.starProjection =
      L.starProjection ∘L ((U.starProjection ∘L V.starProjection) ∘L F.starProjection) := by
    conv_lhs => rw [← h1, ← h2]
    rfl
  rw [h3]
  calc ‖L.starProjection ∘L ((U.starProjection ∘L V.starProjection) ∘L F.starProjection)‖
      ≤ ‖L.starProjection‖ * (‖U.starProjection ∘L V.starProjection‖ * ‖F.starProjection‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖U.starProjection ∘L V.starProjection‖ * 1) :=
        mul_le_mul (Submodule.starProjection_norm_le L)
          (mul_le_mul_of_nonneg_left (Submodule.starProjection_norm_le F) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = ‖U.starProjection ∘L V.starProjection‖ := by ring

/-- **Corollary 5.6**, from Theorem 3 and Lemma 5.8. -/
theorem corollary_5_6_main :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ (i : Lvl n) (s t : ℕ), 1 ≤ s → 1 ≤ t → 2 * s * t ≤ KK n →
      ∀ r : ℝ, 0 < r →
      ∀ (O : Type) [MeasurableSpace O] [StandardBorelSpace O] (μO : Measure O)
        [IsProbabilityMeasure μO] (q : ℕ), 1 ≤ q → ∀ (m : Fin q → ℕ)
        (P : MeasProcess (Coef n) O q m) (pt : Fin q → O × Rec q m → Point (dn n)),
        (∀ k, Measurable (pt k)) →
        (∀ k w (z z' : Rec q m), (∀ j, j < k → z j = z' j) → pt k (w, z) = pt k (w, z')) →
        (∀ k w z b, P.batch k (w, z) b = 0 ∨
          ∃ (j : Lvl n) (p : Deg n), j < i ∧
            (P.batch k (w, z) b = feat j p (pt k (w, z)) ∨
              ∃ v : Point (dn n), P.batch k (w, z) b = fderiv ℝ (feat j p) (pt k (w, z)) v)) →
        (∀ w z, (Finset.univ.filter fun k => P.label k (w, z) = true).card ≤ s ∧
          (Finset.univ.filter fun k => P.label k (w, z) = false).card ≤ t) →
        (∀ w z k l, P.label k (w, z) = true → P.label l (w, z) = false →
          0 < Ccut i (pt k (w, z)) * Ccut i (pt l (w, z)) →
          r ≤ ‖psi i (pt k (w, z)) - psi i (pt l (w, z))‖ ∧
            r ≤ ‖psi i (pt k (w, z)) + psi i (pt l (w, z))‖) →
        2 * Real.sqrt ((s : ℝ) * t) * Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t))) < 1 / 2 →
        ∀ (β : Type) [MeasurableSpace β] (f : O × Rec q m → β), Measurable f →
          TVAtMost ((P.shLaw μO).map f) ((P.indLaw μO).map f)
            (3 / 2 * (2 * Real.sqrt ((s : ℝ) * t) * Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t)))) *
              ∑ k, (m k : ℝ)) := by
  obtain ⟨n0, h58⟩ := lemma_5_8
  refine ⟨n0, fun n hn i s t hs ht hK r hr O _ _ μO _ q hq m P pt _ _ hbatch hcount hsep hρ
    β _ f hf => ?_⟩
  refine theorem_3 μO hq P _ (by positivity) hρ ?_ β f hf
  intro w z
  classical
  -- the points of the local rounds and of the far rounds along `z`
  let A : Finset (Point (dn n)) :=
    (Finset.univ.filter fun k => P.label k (w, z) = true).image fun k => pt k (w, z)
  let B : Finset (Point (dn n)) :=
    (Finset.univ.filter fun k => P.label k (w, z) = false).image fun k => pt k (w, z)
  have hA : A.card ≤ s := Finset.card_image_le.trans (hcount w z).1
  have hB : B.card ≤ t := Finset.card_image_le.trans (hcount w z).2
  have hAB : ∀ x ∈ A, ∀ y ∈ B, 0 < Ccut i x * Ccut i y →
      r ≤ ‖psi i x - psi i y‖ ∧ r ≤ ‖psi i x + psi i y‖ := by
    intro x hx y hy hpos
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    exact hsep w z k l (Finset.mem_filter.1 hk).2 (Finset.mem_filter.1 hl).2 hpos
  have h1 := h58 n hn i s t hs ht hK r hr A B hA hB hAB
  -- the spans of the two groups lie in the observation spaces of their points
  have hmem : ∀ (S : Finset (Point (dn n))) (k : Fin q) (b : Fin (m k)), pt k (w, z) ∈ S →
      P.batch k (w, z) b ∈ obsSpan i (S : Set (Point (dn n))) := by
    intro S k b hk
    rcases hbatch k w z b with h0 | ⟨j, p, hj, h | ⟨v, h⟩⟩
    · rw [h0]; exact Submodule.zero_mem _
    · rw [h]
      exact Submodule.subset_span ⟨j, p, pt k (w, z), hj, Finset.mem_coe.2 hk, Or.inl rfl⟩
    · rw [h]
      exact Submodule.subset_span ⟨j, p, pt k (w, z), hj, Finset.mem_coe.2 hk, Or.inr ⟨v, rfl⟩⟩
  have hL : P.localSpan w z ≤ obsSpan i (A : Set (Point (dn n))) := by
    refine Submodule.span_le.2 ?_
    rintro a ⟨k, b, hlab, rfl⟩
    exact hmem A k b (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlab⟩, rfl⟩)
  have hF : P.farSpan w z ≤ obsSpan i (B : Set (Point (dn n))) := by
    refine Submodule.span_le.2 ?_
    rintro a ⟨k, b, hlab, rfl⟩
    exact hmem B k b (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlab⟩, rfl⟩)
  exact (norm_starProjection_comp_le hL hF).trans h1

end

end SampQueryLB.Dev

end

-- ==================== the statement ====================

section

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory
open SampQueryLB.WarmSLC

theorem solution :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ (i : Lvl n) (s t : ℕ), 1 ≤ s → 1 ≤ t → 2 * s * t ≤ KK n →
      ∀ r : ℝ, 0 < r →
      ∀ (O : Type) [MeasurableSpace O] [StandardBorelSpace O] (μO : Measure O)
        [IsProbabilityMeasure μO] (q : ℕ), 1 ≤ q → ∀ (m : Fin q → ℕ)
        (P : MeasProcess (Coef n) O q m) (pt : Fin q → O × Rec q m → Point (dn n)),
        (∀ k, Measurable (pt k)) →
        (∀ k w (z z' : Rec q m), (∀ j, j < k → z j = z' j) → pt k (w, z) = pt k (w, z')) →
        (∀ k w z b, P.batch k (w, z) b = 0 ∨
          ∃ (j : Lvl n) (p : Deg n), j < i ∧
            (P.batch k (w, z) b = feat j p (pt k (w, z)) ∨
              ∃ v : Point (dn n), P.batch k (w, z) b = fderiv ℝ (feat j p) (pt k (w, z)) v)) →
        (∀ w z, (Finset.univ.filter fun k => P.label k (w, z) = true).card ≤ s ∧
          (Finset.univ.filter fun k => P.label k (w, z) = false).card ≤ t) →
        (∀ w z k l, P.label k (w, z) = true → P.label l (w, z) = false →
          0 < Ccut i (pt k (w, z)) * Ccut i (pt l (w, z)) →
          r ≤ ‖psi i (pt k (w, z)) - psi i (pt l (w, z))‖ ∧
            r ≤ ‖psi i (pt k (w, z)) + psi i (pt l (w, z))‖) →
        2 * Real.sqrt ((s : ℝ) * t) * Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t))) < 1 / 2 →
        ∀ (β : Type) [MeasurableSpace β] (f : O × Rec q m → β), Measurable f →
          TVAtMost ((P.shLaw μO).map f) ((P.indLaw μO).map f)
            (3 / 2 * (2 * Real.sqrt ((s : ℝ) * t) * Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t)))) *
              ∑ k, (m k : ℝ)) :=
  SampQueryLB.Dev.corollary_5_6_main

end
