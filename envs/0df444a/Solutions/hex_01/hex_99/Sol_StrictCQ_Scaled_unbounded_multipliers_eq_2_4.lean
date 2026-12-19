-- Prove2me | solution 1 for StrictCQ.Scaled.unbounded_multipliers_eq_2_4
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T09:29:34.530784+00:00
-- url     : https://prove2.me/submissions/99433367-fc62-44c2-aeeb-9635d81c73b8

import Mathlib
import Definitions.hex_5f.hex_31.Def_StrictCQ_Scaled_Setting
import Definitions.hex_a6.hex_e0.Def_StrictCQ_Scaled_Conditions

open Filter Topology
open scoped InnerProductSpace

namespace StrictCQ.Scaled

lemma grad_cont {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) := by
  have h : gradient f = fun x => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ f x) := rfl
  rw [h]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)

end StrictCQ.Scaled

theorem solution {n m p : ℕ} (C : StrictCQ.Scaled.Constraints n m p) (hC : C.IsC1)
    (xs : EuclideanSpace ℝ (Fin n)) (hxs : xs ∈ C.feasible)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 1 f)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (lam : ℕ → Fin m → ℝ) (mu : ℕ → Fin p → ℝ)
    (hx : Tendsto x atTop (𝓝 xs)) (hmu : ∀ k j, 0 ≤ mu k j)
    (h13 : ∀ j, Tendsto (fun k => min (mu k j) (-(C.g j (x k)))) atTop (𝓝 0))
    (h22 : Tendsto (fun k => (max 1 (max ‖lam k‖ ‖mu k‖))⁻¹ *
      ‖gradient f (x k) + ∑ i, lam k i • gradient (C.h i) (x k) +
        ∑ j, mu k j • gradient (C.g j) (x k)‖) atTop (𝓝 0))
    (hunbdd : ¬ BddAbove (Set.range fun k => max ‖lam k‖ ‖mu k‖)) :
    ∃ (l : Fin m → ℝ) (u : Fin p → ℝ), (∀ j, 0 ≤ u j) ∧ (∀ j, C.g j xs ≠ 0 → u j = 0) ∧
      max ‖l‖ ‖u‖ = 1 ∧
      ∑ i, l i • gradient (C.h i) xs + ∑ j, u j • gradient (C.g j) xs = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℝ, ∀ k, N k = max ‖lam k‖ ‖mu k‖ := ⟨_, fun _ => rfl⟩
  simp only [← hN] at h22 hunbdd
  have hN0 : ∀ k, 0 ≤ N k := fun k => by rw [hN]; exact le_trans (norm_nonneg _) (le_max_left _ _)
  have hunb : ∀ R : ℝ, ∃ᶠ k in atTop, R < N k := by
    intro R
    by_contra hcon
    rw [Filter.not_frequently] at hcon
    obtain ⟨K, hK⟩ := eventually_atTop.1 hcon
    apply hunbdd
    refine ⟨max R (∑ i ∈ Finset.range K, N i), ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : K ≤ k
    · exact le_trans (not_lt.1 (hK k hk)) (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      exact Finset.single_le_sum (f := N) (fun i _ => hN0 i) (Finset.mem_range.2 (not_le.1 hk))
  obtain ⟨φ, hφ, hφN⟩ := Filter.extraction_forall_of_frequently (fun n : ℕ => hunb (n : ℝ))
  have hNpos : ∀ k, 0 < N (φ k) := fun k => lt_of_le_of_lt k.cast_nonneg (hφN k)
  have hNtop : Tendsto (fun k => N (φ k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hφN k).le) tendsto_natCast_atTop_atTop
  have hNinv : Tendsto (fun k => (N (φ k))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNtop
  let z : ℕ → (Fin m → ℝ) × (Fin p → ℝ) := fun k => ((N (φ k))⁻¹ • lam (φ k), (N (φ k))⁻¹ • mu (φ k))
  have hz1 : ∀ k, ‖z k‖ = 1 := by
    intro k
    simp only [z, Prod.norm_def, norm_smul, norm_inv, Real.norm_of_nonneg (hN0 _)]
    rw [← mul_max_of_nonneg _ _ (inv_nonneg.2 (hN0 _)), ← hN]
    exact inv_mul_cancel₀ (hNpos k).ne'
  have hz : ∀ k, z k ∈ Metric.closedBall (0 : (Fin m → ℝ) × (Fin p → ℝ)) 1 := fun k => by
    rw [mem_closedBall_zero_iff, hz1]
  obtain ⟨a, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hz
  have hl : Tendsto (fun k => (N (φ (ψ k)))⁻¹ • lam (φ (ψ k))) atTop (𝓝 a.1) :=
    (continuous_fst.tendsto a).comp hlim
  have hu : Tendsto (fun k => (N (φ (ψ k)))⁻¹ • mu (φ (ψ k))) atTop (𝓝 a.2) :=
    (continuous_snd.tendsto a).comp hlim
  have hψt := hψ.tendsto_atTop
  have hxχ : Tendsto (fun k => x (φ (ψ k))) atTop (𝓝 xs) :=
    hx.comp (hφ.tendsto_atTop.comp hψt)
  have hNinvχ : Tendsto (fun k => (N (φ (ψ k)))⁻¹) atTop (𝓝 0) := hNinv.comp hψt
  have hgf := StrictCQ.Scaled.grad_cont hf
  have hgh := fun i => StrictCQ.Scaled.grad_cont (hC.1 i)
  have hgg := fun j => StrictCQ.Scaled.grad_cont (hC.2 j)
  have hcg := fun j => (hC.2 j).continuous
  refine ⟨a.1, a.2, ?_, ?_, ?_, ?_⟩
  · intro j
    have := (continuous_apply j).tendsto a.2 |>.comp hu
    refine ge_of_tendsto this (Eventually.of_forall fun k => ?_)
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (hNpos _).le) (hmu _ j)
  · intro j hj
    have hneg : C.g j xs < 0 := lt_of_le_of_ne (hxs.2 j) hj
    set c := -(C.g j xs) with hc
    have hcpos : 0 < c := by rw [hc]; linarith
    have hgx : Tendsto (fun k => -(C.g j (x k))) atTop (𝓝 c) := ((hcg j).tendsto xs |>.comp hx).neg
    have hev : ∀ᶠ k in atTop, mu k j = min (mu k j) (-(C.g j (x k))) := by
      filter_upwards [(h13 j).eventually (gt_mem_nhds (half_pos hcpos)),
        hgx.eventually (lt_mem_nhds (half_lt_self hcpos))] with k h1 h2
      rcases min_choice (mu k j) (-(C.g j (x k))) with h | h
      · exact h.symm
      · rw [h] at h1; linarith
    have hmu0 : Tendsto (fun k => mu k j) atTop (𝓝 0) :=
      (h13 j).congr' (hev.mono fun k hk => hk.symm)
    have h1 : Tendsto (fun k => (N (φ (ψ k)))⁻¹ * mu (φ (ψ k)) j) atTop (𝓝 (0 * 0)) :=
      Tendsto.mul hNinvχ (hmu0.comp (hφ.tendsto_atTop.comp hψt))
    have h2 : Tendsto (fun k => (N (φ (ψ k)))⁻¹ * mu (φ (ψ k)) j) atTop (𝓝 (a.2 j)) := by
      refine ((continuous_apply j).tendsto a.2 |>.comp hu).congr (fun k => ?_)
      simp [Function.comp, Pi.smul_apply]
    rw [mul_zero] at h1
    exact tendsto_nhds_unique h2 h1
  · have h1 : Tendsto (fun k => ‖z (ψ k)‖) atTop (𝓝 ‖a‖) :=
      (continuous_norm.tendsto a).comp hlim
    have h2 : Tendsto (fun k => ‖z (ψ k)‖) atTop (𝓝 1) := by
      simp only [hz1]; exact tendsto_const_nhds
    have := tendsto_nhds_unique h1 h2
    rwa [Prod.norm_def] at this
  · set G : ℕ → EuclideanSpace ℝ (Fin n) := fun k => gradient f (x k) +
        ∑ i, lam k i • gradient (C.h i) (x k) + ∑ j, mu k j • gradient (C.g j) (x k) with hG
    have hGN : Tendsto (fun k => (N (φ k))⁻¹ * ‖G (φ k)‖) atTop (𝓝 0) := by
      refine (h22.comp hφ.tendsto_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have h1 : (1 : ℝ) ≤ N (φ k) := by
        have := hφN k
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      simp only [Function.comp, max_eq_right h1]
      rfl
    have hGs : Tendsto (fun k => (N (φ k))⁻¹ • G (φ k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine hGN.congr fun k => ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hN0 _)]
    have hfs : Tendsto (fun k => (N (φ k))⁻¹ • gradient f (x (φ k))) atTop (𝓝 0) := by
      have := Tendsto.smul hNinv ((hgf.tendsto xs).comp (hx.comp hφ.tendsto_atTop))
      simpa using this
    have hT : Tendsto (fun k => ∑ i, ((N (φ k))⁻¹ • lam (φ k)) i • gradient (C.h i) (x (φ k)) +
        ∑ j, ((N (φ k))⁻¹ • mu (φ k)) j • gradient (C.g j) (x (φ k))) atTop (𝓝 0) := by
      have := hGs.sub hfs
      rw [sub_zero] at this
      refine this.congr fun k => ?_
      simp only [hG, smul_add, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]
      abel
    have hT' := hT.comp hψt
    have hlim2 : Tendsto (fun k => ∑ i, ((N (φ (ψ k)))⁻¹ • lam (φ (ψ k))) i • gradient (C.h i) (x (φ (ψ k))) +
        ∑ j, ((N (φ (ψ k)))⁻¹ • mu (φ (ψ k))) j • gradient (C.g j) (x (φ (ψ k)))) atTop
        (𝓝 (∑ i, a.1 i • gradient (C.h i) xs + ∑ j, a.2 j • gradient (C.g j) xs)) := by
      refine Tendsto.add ?_ ?_
      · refine tendsto_finsetSum _ fun i _ => Tendsto.smul ?_ ((hgh i).tendsto xs |>.comp hxχ)
        exact (continuous_apply i).tendsto a.1 |>.comp hl
      · refine tendsto_finsetSum _ fun j _ => Tendsto.smul ?_ ((hgg j).tendsto xs |>.comp hxχ)
        exact (continuous_apply j).tendsto a.2 |>.comp hu
    exact tendsto_nhds_unique hlim2 hT'
