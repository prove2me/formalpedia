-- Prove2me | solution 1 for crossings_in_window
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:44.84546+00:00
-- url     : https://prove2.me/submissions/0cc825d5-6b01-4aef-a778-f465b4251807

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_72.hex_b4.Thm_monotoneOn_of_rderiv_nonneg
public import Theorems.hex_f6.hex_06.Thm_phase_window
public import Theorems.hex_39.hex_d3.Thm_crossingMult_eq_card
public import Theorems.hex_97.hex_ce.Thm_finrank_le_card_of_approx_eigen
public import Theorems.hex_44.hex_fb.Thm_norm_exp_mul_I_sub_sq
public import Theorems.hex_0d.hex_01.Thm_cos_le_cos_of_mem_Icc
public import Theorems.hex_81.hex_4a.Thm_isUnit_one_sub_smul_of_injective

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {n : ℕ} (hn : finrank ℂ F = n) {V A : ℝ → F →L[ℂ] F}
    {tl t₀ tr α δ ε : ℝ} (h₁ : tl ≤ t₀) (h₂ : t₀ ≤ tr)
    (hVu : ∀ t ∈ Icc tl tr, V t ∈ unitary (F →L[ℂ] F)) (hVc : ContinuousOn V (Icc tl tr))
    (hVd : ∀ t ∈ Ico tl tr, HasDerivWithinAt V (I • (V t * A t)) (Ici t) t)
    (hAs : ∀ t ∈ Ico tl tr, IsSelfAdjoint (A t))
    (hApos : ∀ t ∈ Ico tl tr, ∀ x, 0 ≤ RCLike.re ⟪x, A t x⟫_ℂ)
    (hδ0 : 0 < δ)
    (hgapA : ∀ t ∈ Icc tl tr, ∀ y, y ≠ 0 → (V t - exp ((α + δ : ℝ) * I) • 1) y ≠ 0)
    (hgapB : ∀ θ ∈ Icc α (α + δ), ∀ y, y ≠ 0 → (V tl - exp (θ * I) • 1) y ≠ 0)
    (hgapB' : ∀ θ ∈ Icc (α - δ) α, ∀ y, y ≠ 0 → (V tr - exp (θ * I) • 1) y ≠ 0)
    (hεδ : ε ^ 2 < 2 - 2 * Real.cos δ) (Y : Submodule ℂ F)
    (hY : ∀ y ∈ Y, ‖(V t₀ - exp (α * I) • 1) y‖ ≤ ε * ‖y‖) :
    ∃ s : Finset ℝ, ↑s ⊆ Ioo tl tr ∧ (finrank ℂ Y : ℕ∞) ≤ ∑ t ∈ s, crossingMult V α t := by
  classical
  set β : ℝ := α + δ with hβ
  have hle : tl ≤ tr := h₁.trans h₂
  obtain ⟨φ, hφc, hφe, hφd, hφr⟩ := phase_window hn (β := β) hle hVu hVc hVd hAs
    (fun t ht => isUnit_one_sub_smul_of_injective (V t) β (hgapA t ht))
  haveI : Nonempty (OrthonormalBasis (Fin n) ℂ F) :=
    ⟨(stdOrthonormalBasis ℂ F).reindex (finCongr hn)⟩
  choose! u hu using hφd
  have hmono : ∀ k, MonotoneOn (φ k) (Icc tl tr) := fun k =>
    monotoneOn_of_rderiv_nonneg (hφc k).continuousOn (fun t ht => hu t ht k)
      (fun t ht => hApos t ht _)
  have hexcl : ∀ t ∈ Icc tl tr, ∀ k, ∃ y : F, y ≠ 0 ∧ (V t - exp (φ k t * I) • 1) y = 0 := by
    intro t ht k
    obtain ⟨e, he⟩ := hφe t ht
    exact ⟨e k, e.orthonormal.ne_zero k, by simp [he]⟩
  have hlow : ∀ k, φ k tl < α := by
    intro k
    by_contra hcon; push_neg at hcon
    obtain ⟨y, hy0, hy⟩ := hexcl tl ⟨le_rfl, hle⟩ k
    exact hgapB _ ⟨hcon, (hφr k tl).2.le⟩ y hy0 hy
  have hhigh : ∀ k, φ k tr ∉ Icc (α - δ) α := by
    intro k hk
    obtain ⟨y, hy0, hy⟩ := hexcl tr ⟨hle, le_rfl⟩ k
    exact hgapB' _ hk y hy0 hy
  obtain ⟨e₀, he₀⟩ := hφe t₀ ⟨h₁, h₂⟩
  set K' := Finset.univ.filter fun k => ‖exp (φ k t₀ * I) - exp (α * I)‖ ≤ ε with hK'
  have hcard : finrank ℂ Y ≤ K'.card :=
    finrank_le_card_of_approx_eigen hn e₀ (V t₀) _ he₀ _ Y hY
  have hcross : ∀ k ∈ K', ∃ τ ∈ Ioo tl tr, φ k τ = α := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    have h0 : α - δ < φ k t₀ := by
      by_contra hcon; push_neg at hcon
      have hr := hφr k t₀
      have hcos : Real.cos (φ k t₀ - α) ≤ Real.cos δ := by
        rw [← Real.cos_neg, neg_sub]
        exact cos_le_cos_of_mem_Icc hδ0.le (by linarith) (by linarith [hr.1])
      have h1 := norm_exp_mul_I_sub_sq (φ k t₀) α
      have h2 : ‖exp (φ k t₀ * I) - exp (α * I)‖ ^ 2 ≤ ε ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hk' 2
      linarith
    have hup : α < φ k tr := by
      have hm := hmono k ⟨h₁, h₂⟩ ⟨hle, le_rfl⟩ h₂
      by_contra hcon; push_neg at hcon
      exact hhigh k ⟨by linarith, hcon⟩
    obtain ⟨τ, hτ, hτα⟩ := intermediate_value_Ioo hle (hφc k).continuousOn ⟨hlow k, hup⟩
    exact ⟨τ, hτ, hτα⟩
  choose! τ hτ hτα using hcross
  refine ⟨K'.image τ, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
    exact hτ k hk
  · have hmult : ∀ t ∈ K'.image τ,
        ((K'.filter fun k => τ k = t).card : ℕ∞) ≤ crossingMult V α t := by
      intro t ht
      obtain ⟨k, hk, hkt⟩ := Finset.mem_image.1 ht
      obtain ⟨e, he⟩ := hφe t (hkt ▸ Ioo_subset_Icc_self (hτ k hk))
      rw [crossingMult_eq_card e (fun j => φ j t) he]
      norm_cast
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hjK, hjτ⟩ := Finset.mem_filter.1 hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hjτ, hτα j hjK]
    calc (finrank ℂ Y : ℕ∞) ≤ K'.card := by exact_mod_cast hcard
      _ = ∑ t ∈ K'.image τ, ((K'.filter fun k => τ k = t).card : ℕ∞) := by
          rw [Finset.card_eq_sum_card_image τ K']; push_cast; rfl
      _ ≤ _ := Finset.sum_le_sum hmult
