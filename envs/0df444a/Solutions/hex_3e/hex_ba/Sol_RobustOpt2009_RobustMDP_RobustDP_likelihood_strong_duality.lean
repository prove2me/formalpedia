-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.likelihood_strong_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:17:28.90218+00:00
-- url     : https://prove2.me/submissions/00b26abe-1105-477b-b8af-6c3cb9e2cefa

import Mathlib
import Theorems.hex_72.hex_3e.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_worst_case
import Theorems.hex_e5.hex_b0.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_weak_duality

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (μ₁ μ₂ ρ : ℝ) (hμ : ∀ j, v j < μ₁) (h12 : μ₁ ≤ μ₂)
    (hlo : ∑ j, q j * Real.log (q j / ((1 / ∑ k, q k / (μ₂ - v k)) * q j / (μ₂ - v j))) ≤ ρ)
    (hhi : ρ ≤ ∑ j, q j * Real.log (q j / ((1 / ∑ k, q k / (μ₁ - v k)) * q j / (μ₁ - v j)))) :
    ∃ η > 0, ∃ μ, (∀ j, v j < μ) ∧
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
          {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧ ∑ j, q j * Real.log (q j / p j) ≤ ρ})
        (μ + η * (ρ - 1) + η * ∑ j, q j * Real.log (η / (μ - v j))) ∧
      ∀ η' > 0, ∀ μ', (∀ j, v j < μ') →
        μ + η * (ρ - 1) + η * ∑ j, q j * Real.log (η / (μ - v j)) ≤
          μ' + η' * (ρ - 1) + η' * ∑ j, q j * Real.log (η' / (μ' - v j)) := by
  have hn : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hq.2; simp at this
  obtain ⟨j0⟩ := hn
  set S : ℝ → ℝ := fun μ => ∑ k, q k / (μ - v k) with hS
  have hSpos : ∀ μ, μ₁ ≤ μ → 0 < S μ := fun μ hm =>
    Finset.sum_pos (fun k _ => div_pos (hqpos k) (by linarith [hμ k])) ⟨j0, Finset.mem_univ _⟩
  set G : ℝ → ℝ := fun μ => ∑ j, q j * Real.log (q j / ((1 / S μ) * q j / (μ - v j))) with hG
  have hGc : ContinuousOn G (Set.Icc μ₁ μ₂) := by
    have hd : ∀ j, ∀ μ ∈ Set.Icc μ₁ μ₂, μ - v j ≠ 0 := fun j μ hm => by
      have := hμ j; have := hm.1; intro h; linarith
    have hSc : ContinuousOn S (Set.Icc μ₁ μ₂) := by
      simp only [hS]
      exact continuousOn_finsetSum _ fun k _ =>
        ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) (hd k)
    refine continuousOn_finsetSum _ fun j _ => ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.log ?_ ?_
    · refine ContinuousOn.div continuousOn_const ?_ ?_
      · refine ContinuousOn.div (ContinuousOn.mul ?_ continuousOn_const)
          (continuousOn_id.sub continuousOn_const) (hd j)
        exact ContinuousOn.div continuousOn_const hSc fun μ hm => (hSpos μ hm.1).ne'
      · intro μ hm
        have := hSpos μ hm.1; have := hqpos j; have := hd j μ hm
        positivity
    · intro μ hm
      have := hSpos μ hm.1; have := hqpos j; have := hd j μ hm
      positivity
  obtain ⟨μ, hm, hGμ⟩ := intermediate_value_Icc' h12 hGc ⟨hlo, hhi⟩
  have hvμ : ∀ j, v j < μ := fun j => lt_of_lt_of_le (hμ j) hm.1
  have hSp := hSpos μ hm.1
  set η := 1 / S μ with hηdef
  have hη : 0 < η := one_div_pos.mpr hSp
  have hsum : ∑ j, η * q j / (μ - v j) = 1 := by
    have : ∑ j, η * q j / (μ - v j) = η * S μ := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hηdef]; field_simp
  have hwc := RobustOpt2009.RobustMDP.RobustDP.likelihood_worst_case q hq hqpos v η μ ρ
    hη hvμ hsum hGμ
  -- dual value at (η, μ) equals μ - η
  have hlog : ∑ j, q j * Real.log (η / (μ - v j)) = -ρ := by
    rw [← hGμ, hG, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hq0 := (hqpos j).ne'
    have hd : μ - v j ≠ 0 := (sub_pos.mpr (hvμ j)).ne'
    have : q j / ((1 / S μ) * q j / (μ - v j)) = (η / (μ - v j))⁻¹ := by
      rw [hηdef]; field_simp
    rw [this, Real.log_inv]; ring
  have hval : μ + η * (ρ - 1) + η * ∑ j, q j * Real.log (η / (μ - v j)) = μ - η := by
    rw [hlog]; ring
  refine ⟨η, hη, μ, hvμ, by rw [hval]; exact hwc, fun η' hη' μ' hμ' => ?_⟩
  rw [hval]
  obtain ⟨p, hp, hpv⟩ := hwc.1
  rw [← hpv]
  exact RobustOpt2009.RobustMDP.RobustDP.likelihood_weak_duality q hq hqpos ρ η' μ' hη' v hμ' p hp
