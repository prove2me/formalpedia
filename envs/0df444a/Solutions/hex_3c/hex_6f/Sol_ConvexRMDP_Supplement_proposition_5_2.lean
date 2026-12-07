-- Prove2me | solution 1 for ConvexRMDP.Supplement.proposition_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:58:15.528537+00:00
-- url     : https://prove2.me/submissions/f68b18f0-14b3-4e31-99c8-e1ddea23eb26

import Mathlib
import Definitions.hex_55.hex_35.Def_ConvexRMDP_Supplement_conj
import Definitions.hex_f0.hex_d9.Def_ConvexRMDP_Supplement_geoMean

open ConvexRMDP
open ConvexRMDP.Supplement

/-- **Proposition 5.2** (Grand-Clément & Petrik, arXiv:2209.10187v2, p.17; proof in App. D, p.30).
Let `x ∈ [1,+∞)^S` and `f(p) = ∏_{s'} x_{s'}^{γ p_{s'}}` as in (5.4). If `x = (1,…,1)`, then
`f*(y) = −1` if `y = 0` and `+∞` otherwise. When `x_{s̄} > 1` for some `s̄ ∈ S`, then
`f*(y) = (α/γ) log(α/γ) − α/γ` if `y = α log(x)` for some `α ∈ ℝ₊`, and `+∞` otherwise
(convention `α log α = 0` for `α = 0`).

**Formalization Note.** `f` is `geoMean γ x`, defined on all of `ℝ^S`, and `f*` is `conj`, the
supremum over all of `ℝ^S` (App. D). `log(x)` is the vector `(log x_{s'})_{s'}`. Lean's
`Real.log 0 = 0` gives the convention `0 log 0 = 0`. `γ ∈ (0,1)` is the discount factor. -/
theorem solution {S : Type*} [Fintype S] (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (x : S → ℝ) (hx : ∀ s, 1 ≤ x s) :
    (x = (fun _ => 1) → ∀ y : S → ℝ,
        conj (fun p => ((geoMean γ x p : ℝ) : EReal)) y =
          if y = 0 then ((-1 : ℝ) : EReal) else ⊤) ∧
      ((∃ s, 1 < x s) →
        (∀ α : ℝ, 0 ≤ α →
          conj (fun p => ((geoMean γ x p : ℝ) : EReal)) (fun s => α * Real.log (x s)) =
            (((α / γ) * Real.log (α / γ) - α / γ : ℝ) : EReal)) ∧
        (∀ y : S → ℝ, (¬ ∃ α : ℝ, 0 ≤ α ∧ y = fun s => α * Real.log (x s)) →
          conj (fun p => ((geoMean γ x p : ℝ) : EReal)) y = ⊤)) := by
            set ℓ : S → ℝ := fun s => Real.log (x s) with hℓ
            have hf : ∀ p, geoMean γ x p = Real.exp (γ * ∑ s, ℓ s * p s) := by
              intro p
              unfold geoMean
              rw [Finset.mul_sum, Real.exp_sum]
              refine Finset.prod_congr rfl (fun s _ => ?_)
              rw [Real.rpow_def_of_pos (by linarith [hx s])]
              simp only [hℓ]; ring_nf
            have hconj : ∀ y, conj (fun p => ((geoMean γ x p : ℝ) : EReal)) y
                = ⨆ p : S → ℝ, (((∑ s, y s * p s) - Real.exp (γ * ∑ s, ℓ s * p s) : ℝ) : EReal) := by
              intro y
              unfold conj
              congr 1; funext p
              show (↑(∑ i, y i * p i) : EReal) - ↑(geoMean γ x p) = _
              rw [hf, EReal.coe_sub]
            have hsq : ∀ q : S → ℝ, ∑ s, q s * q s = 0 → q = 0 := by
              intro q hq
              have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => mul_self_nonneg (q s))).1 hq
              funext s
              have h1 := this s (Finset.mem_univ s)
              simpa using h1
            have htop : ∀ y : S → ℝ, (∃ p : S → ℝ, ∑ s, ℓ s * p s ≤ 0 ∧ 0 < ∑ s, y s * p s) →
                conj (fun p => ((geoMean γ x p : ℝ) : EReal)) y = ⊤ := by
              rintro y ⟨p, hp1, hp2⟩
              rw [hconj, EReal.eq_top_iff_forall_lt]
              intro M
              set b := ∑ s, y s * p s
              set a := ∑ s, ℓ s * p s
              set t := (|M| + 2) / b with ht
              have ht0 : 0 ≤ t := div_nonneg (by positivity) hp2.le
              have htb : t * b = |M| + 2 := by rw [ht]; field_simp
              refine lt_iSup_iff.2 ⟨fun s => t * p s, ?_⟩
              have e1 : ∑ s, y s * (t * p s) = t * b := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by ring)
              have e2 : ∑ s, ℓ s * (t * p s) = t * a := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by ring)
              rw [e1, e2, EReal.coe_lt_coe_iff]
              have : Real.exp (γ * (t * a)) ≤ 1 := by
                rw [Real.exp_le_one_iff]
                have : t * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hp1
                nlinarith
              have := le_abs_self M
              linarith

            refine ⟨?_, ?_⟩
            · intro h1 y
              have hℓ0 : ∀ s, ℓ s = 0 := by intro s; simp [hℓ, h1]
              split_ifs with hy
              · subst hy; rw [hconj]; simp [hℓ0]
              · apply htop
                refine ⟨y, by simp [hℓ0], ?_⟩
                exact lt_of_le_of_ne (Finset.sum_nonneg (fun s _ => mul_self_nonneg (y s)))
                  (fun h => hy (hsq y h.symm))
            · rintro ⟨s0, hs0⟩
              have hℓnn : ∀ s, 0 ≤ ℓ s := fun s => Real.log_nonneg (hx s)
              set N := ∑ s, ℓ s * ℓ s with hNdef
              have hN : 0 < N := Finset.sum_pos' (fun s _ => mul_self_nonneg _)
                ⟨s0, Finset.mem_univ _, by have : 0 < ℓ s0 := Real.log_pos hs0; positivity⟩
              refine ⟨?_, ?_⟩
              · intro α hα
                have hT : ∀ t, ∑ s, ℓ s * ((t / N) * ℓ s) = t := by
                  intro t
                  have : ∑ s, ℓ s * ((t / N) * ℓ s) = (t / N) * N := by
                    rw [hNdef, Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by ring)
                  rw [this]; field_simp
                have hy : ∀ p : S → ℝ, ∑ s, (α * Real.log (x s)) * p s = α * ∑ s, ℓ s * p s := by
                  intro p; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by simp only [hℓ]; ring)
                rw [hconj]
                simp only [hy]
                rcases hα.eq_or_lt with h0 | hpos
                · subst h0
                  simp only [zero_mul, zero_div, Real.log_zero, mul_zero, sub_zero, zero_sub]
                  apply le_antisymm
                  · exact iSup_le (fun p => EReal.coe_le_coe_iff.2 (by linarith [Real.exp_pos (γ * ∑ s, ℓ s * p s)]))
                  · apply le_of_forall_lt
                    intro c hc
                    obtain ⟨r, hcr, hr0⟩ := EReal.lt_iff_exists_real_btwn.1 hc
                    have hr0' : r < 0 := EReal.coe_lt_coe_iff.1 hr0
                    refine lt_of_lt_of_le hcr ?_
                    refine le_iSup_of_le (fun s => (((Real.log (-r) - 1) / γ) / N) * ℓ s) ?_
                    rw [hT, EReal.coe_le_coe_iff]
                    have : γ * ((Real.log (-r) - 1) / γ) = Real.log (-r) - 1 := by field_simp
                    rw [this]
                    have h2 : Real.exp (Real.log (-r) - 1) < Real.exp (Real.log (-r)) :=
                      Real.exp_lt_exp.2 (by linarith)
                    rw [Real.exp_log (by linarith)] at h2
                    linarith
                · set c := α / γ with hcdef
                  have hc : 0 < c := div_pos hpos hγ0
                  have hαc : α = c * γ := by rw [hcdef]; field_simp
                  apply le_antisymm
                  · refine iSup_le (fun p => EReal.coe_le_coe_iff.2 ?_)
                    set u := γ * ∑ s, ℓ s * p s with hu
                    have h1 : α * ∑ s, ℓ s * p s = c * u := by rw [hu, hαc]; ring
                    have h2 : Real.exp u = c * Real.exp (u - Real.log c) := by
                      rw [Real.exp_sub, Real.exp_log hc]; field_simp
                    have h3 := Real.add_one_le_exp (u - Real.log c)
                    rw [h1, h2]
                    nlinarith
                  · refine le_iSup_of_le (fun s => ((Real.log c / γ) / N) * ℓ s) ?_
                    rw [hT, EReal.coe_le_coe_iff]
                    have : γ * (Real.log c / γ) = Real.log c := by field_simp
                    rw [this, Real.exp_log hc, hαc]
                    apply le_of_eq; field_simp
              · intro y hy
                apply htop
                by_contra hne
                push_neg at hne
                apply hy
                set α := (∑ s, y s * ℓ s) / N with hαdef
                refine ⟨α, ?_, ?_⟩
                · have := hne (fun s => - ℓ s) (by simp only [mul_neg, Finset.sum_neg_distrib]; linarith)
                  simp only [mul_neg, Finset.sum_neg_distrib] at this
                  exact div_nonneg (by linarith) hN.le
                · set q : S → ℝ := fun s => y s - α * ℓ s with hqdef
                  have hq1 : ∑ s, ℓ s * q s = 0 := by
                    have : ∑ s, ℓ s * q s = ∑ s, y s * ℓ s - α * N := by
                      rw [hNdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
                      exact Finset.sum_congr rfl (fun s _ => by rw [hqdef]; ring)
                    rw [this, hαdef, div_mul_cancel₀ _ hN.ne']; ring
                  have hq2 : ∑ s, y s * q s ≤ 0 := hne q hq1.le
                  have hq3 := hne (fun s => - q s) (by simp only [mul_neg, Finset.sum_neg_distrib]; linarith)
                  simp only [mul_neg, Finset.sum_neg_distrib] at hq3
                  have hqq : ∑ s, q s * q s = ∑ s, y s * q s - α * ∑ s, ℓ s * q s := by
                    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                    exact Finset.sum_congr rfl (fun s _ => by rw [hqdef]; ring)
                  have h0 := hsq q (by rw [hqq, hq1]; linarith)
                  funext s
                  have h5 : y s - α * ℓ s = 0 := congrFun h0 s
                  have h6 : ℓ s = Real.log (x s) := rfl
                  rw [← h6]; linarith
