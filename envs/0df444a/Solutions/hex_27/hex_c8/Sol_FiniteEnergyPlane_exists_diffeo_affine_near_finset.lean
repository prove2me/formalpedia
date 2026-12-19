-- Prove2me | solution 1 for FiniteEnergyPlane.exists_diffeo_affine_near_finset
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T16:05:01.46355+00:00
-- url     : https://prove2.me/submissions/b7c87784-2715-4d1e-b45c-14af47ee6c5e

import Mathlib
import Theorems.hex_5d.hex_96.Thm_FiniteEnergyPlane_exists_homeomorph_of_norm_fderiv_sub_id_le



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem secD_bound {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
  have h : ∀ k : ℕ, ∃ M, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M := fun k =>
    (hf.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv k)
  choose M hM using h
  refine ⟨∑ k ∈ Finset.range 4, |M k|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun k hk x => (hM k x).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))

/-- Diffeomorphisms close to the identity with prescribed affine behaviour near finitely many points. -/
theorem exists_diffeo_affine_near_finset_aux (Γ₀ : Finset ℂ) (r : ℝ) (hr : 0 < r)
    (hsep : ∀ w ∈ Γ₀, ∀ w' ∈ Γ₀, w ≠ w' → 4 * r ≤ dist w w') (κ : ℝ) (hκ : 0 < κ) :
    ∃ μ > 0, ∀ z L : ℂ → ℂ, (∀ w ∈ Γ₀, ‖z w - w‖ ≤ μ ∧ ‖L w - 1‖ ≤ μ) →
      ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ Function.Bijective ψ ∧
        (∀ w ∈ Γ₀, ∀ x, ‖x - w‖ ≤ 5 * r / 4 → ψ x = z w + L w * (x - w)) ∧
        (∀ x, (∀ w ∈ Γ₀, 7 * r / 4 ≤ ‖x - w‖) → ψ x = x) ∧
        ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) x‖ ≤ κ := by
  classical
  let f : ContDiffBump (0 : ℂ) := ⟨5 * r / 4, 7 * r / 4, by positivity, by linarith⟩
  have hf1 : ∀ y : ℂ, ‖y‖ ≤ 5 * r / 4 → f y = 1 := fun y hy =>
    f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)
  have hf0 : ∀ y : ℂ, 7 * r / 4 ≤ ‖y‖ → f y = 0 := fun y hy =>
    f.zero_of_le_dist (by rw [dist_zero_right]; exact hy)
  have hfs : ContDiff ℝ ∞ f := f.contDiff
  set A : ℂ → ℂ := fun y => f y • (1 : ℂ) with hA
  set B : ℂ → ℂ := fun y => f y • y with hB
  have hAs : ContDiff ℝ ∞ A := hfs.smul contDiff_const
  have hBs : ContDiff ℝ ∞ B := hfs.smul contDiff_id
  obtain ⟨M₁, hM₁0, hM₁⟩ := secD_bound hAs (f.hasCompactSupport.smul_right)
  obtain ⟨M₂, hM₂0, hM₂⟩ := secD_bound hBs (f.hasCompactSupport.smul_right)
  set N : ℝ := Γ₀.card * (M₁ + M₂) + 1 with hN
  have hN0 : 0 < N := by rw [hN]; positivity
  set κ' := min κ (1 / 2) with hκ'
  have hκ'0 : 0 < κ' := by rw [hκ']; positivity
  refine ⟨κ' / N, by positivity, fun z L hzL => ?_⟩
  set μ := κ' / N with hμ
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  set D : ℂ → ℂ → ℂ := fun w x => (z w - w) • A (x - w) + (L w - 1) • B (x - w) with hD
  have hDs : ∀ w, ContDiff ℝ ∞ (D w) := fun w =>
    ((hAs.comp (contDiff_id.sub contDiff_const)).const_smul _).add
      ((hBs.comp (contDiff_id.sub contDiff_const)).const_smul _)
  have hDb : ∀ w ∈ Γ₀, ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k (D w) x‖ ≤ μ * (M₁ + M₂) := by
    intro w hw k hk x
    have hfin : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have h1 : ContDiffAt ℝ k (fun x => A (x - w)) x :=
      ((hAs.comp (contDiff_id.sub contDiff_const)).of_le hfin).contDiffAt
    have h2 : ContDiffAt ℝ k (fun x => B (x - w)) x :=
      ((hBs.comp (contDiff_id.sub contDiff_const)).of_le hfin).contDiffAt
    have e1 : iteratedFDeriv ℝ k (D w) x = (z w - w) • iteratedFDeriv ℝ k A (x - w) +
        (L w - 1) • iteratedFDeriv ℝ k B (x - w) := by
      have e2 : iteratedFDeriv ℝ k (fun x => (z w - w) • A (x - w)) x =
          (z w - w) • iteratedFDeriv ℝ k (fun x => A (x - w)) x :=
        iteratedFDeriv_const_smul_apply (a := z w - w) h1
      have e3 : iteratedFDeriv ℝ k (fun x => (L w - 1) • B (x - w)) x =
          (L w - 1) • iteratedFDeriv ℝ k (fun x => B (x - w)) x :=
        iteratedFDeriv_const_smul_apply (a := L w - 1) h2
      rw [iteratedFDeriv_comp_sub] at e2 e3
      rw [← e2, ← e3]
      exact iteratedFDeriv_add_apply (f := fun x => (z w - w) • A (x - w))
        (g := fun x => (L w - 1) • B (x - w)) (h1.const_smul _) (h2.const_smul _)
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, mul_add]
    exact add_le_add (mul_le_mul (hzL w hw).1 (hM₁ k hk _) (norm_nonneg _) hμ0.le)
      (mul_le_mul (hzL w hw).2 (hM₂ k hk _) (norm_nonneg _) hμ0.le)
  set ψ : ℂ → ℂ := fun x => x + ∑ w ∈ Γ₀, D w x with hψ
  have hψs : ContDiff ℝ ∞ ψ := contDiff_id.add (ContDiff.sum fun w _ => hDs w)
  have hder : ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) x‖ ≤ κ' := by
    intro k hk x
    have e1 : (fun x => ψ x - x) = fun x => ∑ w ∈ Γ₀, D w x := by
      funext x; simp only [hψ, add_sub_cancel_left]
    have hfin : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    rw [e1, iteratedFDeriv_fun_sum_apply fun w _ => ((hDs w).of_le hfin).contDiffAt]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun w hw => hDb w hw k hk x).trans ?_)
    rw [nsmul_eq_mul]
    calc (Γ₀.card : ℝ) * (μ * (M₁ + M₂)) = μ * (Γ₀.card * (M₁ + M₂)) := by ring
      _ ≤ μ * N := mul_le_mul_of_nonneg_left (by rw [hN]; linarith) hμ0.le
      _ = κ' := by rw [hμ]; field_simp
  refine ⟨ψ, hψs, ?_, fun w hw x hx => ?_, fun x hx => ?_,
    fun k hk x => (hder k hk x).trans (min_le_left _ _)⟩
  · obtain ⟨e, he, -⟩ := exists_homeomorph_of_norm_fderiv_sub_id_le ψ hψs fun x => by
      have h1 := (hder 1 (by norm_num) x).trans (min_le_right _ _)
      rw [norm_iteratedFDeriv_one] at h1
      have h2 : fderiv ℝ (fun x => ψ x - x) x = fderiv ℝ ψ x - ContinuousLinearMap.id ℝ ℂ :=
        (((hψs.differentiable (by simp)) x).hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
      rwa [h2] at h1
    rw [← he]; exact e.bijective
  · have h1 : ∑ w' ∈ Γ₀, D w' x = D w x := by
      refine Finset.sum_eq_single w (fun w' hw' hne => ?_) fun h => absurd hw h
      have h2 := hsep w hw w' hw' (Ne.symm hne)
      have h3 : 7 * r / 4 ≤ ‖x - w'‖ := by
        have h4 : ‖w - w'‖ ≤ ‖x - w‖ + ‖x - w'‖ := by
          rw [show w - w' = (x - w') - (x - w) by ring, add_comm]; exact norm_sub_le _ _
        rw [dist_eq_norm] at h2
        linarith
      simp only [hD, hA, hB, hf0 _ h3, zero_smul, smul_zero, add_zero]
    have h2 : ψ x = x + D w x := by simp only [hψ, h1]
    have h3 : D w x = (z w - w) • (f (x - w) • (1 : ℂ)) + (L w - 1) • (f (x - w) • (x - w)) := rfl
    rw [h2, h3, hf1 _ hx]
    simp only [one_smul, smul_eq_mul, mul_one]
    ring
  · have h1 : ∑ w ∈ Γ₀, D w x = 0 := Finset.sum_eq_zero fun w hw => by
      simp only [hD, hA, hB, hf0 _ (hx w hw), zero_smul, smul_zero, add_zero]
    simp only [hψ, h1, add_zero]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem solution (Γ₀ : Finset ℂ) (r : ℝ) (hr : 0 < r)
    (hsep : ∀ w ∈ Γ₀, ∀ w' ∈ Γ₀, w ≠ w' → 4 * r ≤ dist w w') (κ : ℝ) (hκ : 0 < κ) :
    ∃ μ > 0, ∀ z L : ℂ → ℂ, (∀ w ∈ Γ₀, ‖z w - w‖ ≤ μ ∧ ‖L w - 1‖ ≤ μ) →
      ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ Function.Bijective ψ ∧
        (∀ w ∈ Γ₀, ∀ x, ‖x - w‖ ≤ 5 * r / 4 → ψ x = z w + L w * (x - w)) ∧
        (∀ x, (∀ w ∈ Γ₀, 7 * r / 4 ≤ ‖x - w‖) → ψ x = x) ∧
        ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) x‖ ≤ κ :=
  exists_diffeo_affine_near_finset_aux Γ₀ r hr hsep κ hκ
