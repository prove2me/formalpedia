-- Prove2me | solution 1 for TrustIPM.taylor_eq_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T16:13:55.684702+00:00
-- url     : https://prove2.me/submissions/33326bd5-5658-48c8-a300-4ecfedb0df0f

import Mathlib
import Definitions.hex_9c.hex_9a.Def_TrustIPM_HasLipDerivOn

open TrustIPM

private lemma hasDerivAt_taylor_term (c : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ (j + 1) * c / (Nat.factorial (j + 1) : ℝ))
      (t ^ j * c / (Nat.factorial j : ℝ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * t ^ j) t := by
    simpa using hasDerivAt_pow (j + 1) t
  have h2 : HasDerivAt (fun s : ℝ => s ^ (j + 1) * (c / (Nat.factorial (j + 1) : ℝ)))
      ((((j + 1 : ℕ) : ℝ) * t ^ j) * (c / (Nat.factorial (j + 1) : ℝ))) t :=
    h1.mul_const _
  have hfun : (fun s : ℝ => s ^ (j + 1) * c / (Nat.factorial (j + 1) : ℝ)) =
      (fun s : ℝ => s ^ (j + 1) * (c / (Nat.factorial (j + 1) : ℝ))) := by
    ext s; ring
  rw [hfun]
  convert h2 using 1
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  field_simp [hne]

private lemma iteratedDeriv_comp_iteratedDeriv (k q : ℕ) (g : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv q g) = iteratedDeriv (k + q) g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma taylor_eq_4_zero (m : ℕ) (L : ℝ) (hL : 0 < L) :
    ∀ (h : ℝ → ℝ), (∀ k ≤ m, Differentiable ℝ (iteratedDeriv k h)) →
    ∀ θ : ℝ, HasLipDerivOn m L h (Set.uIcc 0 θ) →
      |(∑ i ∈ Finset.range (m + 1), θ ^ i * iteratedDeriv i h 0 / (Nat.factorial i : ℝ)) - h θ| ≤
        L * |θ| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  induction m with
  | zero =>
    intro h _ θ hlip
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
    rcases le_total 0 θ with hθ | hθ
    · have hsub : Set.Icc 0 θ ⊆ Set.uIcc 0 θ := by simp [Set.uIcc_of_le hθ]
      have := hlip 0 θ hθ hsub
      simpa [iteratedDeriv_zero] using this
    · have hsub : Set.Icc θ 0 ⊆ Set.uIcc 0 θ := by simp [Set.uIcc_of_ge hθ]
      have := hlip θ 0 hθ hsub
      rw [abs_sub_comm]
      simpa [iteratedDeriv_zero] using this
  | succ m ih =>
    intro h hdiff θ hlip
    let h' : ℝ → ℝ := deriv h
    have hiter : ∀ k, iteratedDeriv k h' = iteratedDeriv (k + 1) h := fun k => by
      rw [iteratedDeriv_succ']
    have hdiff' : ∀ k ≤ m, Differentiable ℝ (iteratedDeriv k h') := by
      intro k hk
      rw [hiter]
      exact hdiff (k + 1) (Nat.succ_le_succ hk)
    let R : ℝ → ℝ := fun t =>
      (∑ i ∈ Finset.range (m + 2), t ^ i * iteratedDeriv i h 0 / (Nat.factorial i : ℝ)) - h t
    let R' : ℝ → ℝ := fun t =>
      (∑ j ∈ Finset.range (m + 1), t ^ j * iteratedDeriv j h' 0 / (Nat.factorial j : ℝ)) - h' t
    have hR0 : R 0 = 0 := by
      simp only [R, Finset.sum_range_succ']
      have hsum0 : ∑ k ∈ Finset.range (m + 1),
          (0 : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) h 0 / (Nat.factorial (k + 1) : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp [zero_pow (Nat.succ_ne_zero k)]
      simp [iteratedDeriv_zero]
    have hRderiv : ∀ t : ℝ, HasDerivAt R (R' t) t := by
      intro t
      have hsum : HasDerivAt
          (fun s : ℝ => ∑ i ∈ Finset.range (m + 2),
            s ^ i * iteratedDeriv i h 0 / (Nat.factorial i : ℝ))
          (∑ j ∈ Finset.range (m + 1), t ^ j * iteratedDeriv j h' 0 / (Nat.factorial j : ℝ)) t := by
        have hrew : (fun s : ℝ => ∑ i ∈ Finset.range (m + 2),
              s ^ i * iteratedDeriv i h 0 / (Nat.factorial i : ℝ)) =
            (fun s : ℝ => (∑ j ∈ Finset.range (m + 1),
              s ^ (j + 1) * iteratedDeriv (j + 1) h 0 / (Nat.factorial (j + 1) : ℝ)) + h 0) := by
          ext s
          rw [Finset.sum_range_succ']
          simp [iteratedDeriv_zero]
        rw [hrew]
        have hsum_d : HasDerivAt
            (fun s : ℝ => ∑ j ∈ Finset.range (m + 1),
              s ^ (j + 1) * iteratedDeriv (j + 1) h 0 / (Nat.factorial (j + 1) : ℝ))
            (∑ j ∈ Finset.range (m + 1),
              t ^ j * iteratedDeriv (j + 1) h 0 / (Nat.factorial j : ℝ)) t :=
          HasDerivAt.fun_sum (fun j _ => hasDerivAt_taylor_term (iteratedDeriv (j + 1) h 0) j t)
        have hsum_d' : HasDerivAt
            (fun s : ℝ => (∑ j ∈ Finset.range (m + 1),
              s ^ (j + 1) * iteratedDeriv (j + 1) h 0 / (Nat.factorial (j + 1) : ℝ)) + h 0)
            ((∑ j ∈ Finset.range (m + 1),
              t ^ j * iteratedDeriv (j + 1) h 0 / (Nat.factorial j : ℝ)) + 0) t :=
          hsum_d.add (hasDerivAt_const t (h 0))
        simpa [hiter] using hsum_d'
      have hh : HasDerivAt h (h' t) t := (hdiff 0 (Nat.zero_le _) t).hasDerivAt
      exact hsum.sub hh
    have hRdiff : Differentiable ℝ R := fun t => (hRderiv t).differentiableAt
    have hR'bound : ∀ t ∈ Set.uIcc 0 θ,
        |R' t| ≤ L * |t| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
      intro t ht
      have hlip' : HasLipDerivOn m L h' (Set.uIcc 0 t) := by
        intro θ₁ θ₂ hle hsub
        rw [hiter]
        have hsub' : Set.Icc θ₁ θ₂ ⊆ Set.uIcc 0 θ :=
          hsub.trans (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht)
        exact hlip θ₁ θ₂ hle hsub'
      exact ih h' hdiff' t hlip'
    show |R θ| ≤ L * |θ| ^ (m + 2) / (Nat.factorial (m + 2) : ℝ)
    rcases le_total 0 θ with hθ | hθ
    · let B : ℝ → ℝ := fun t => L * t ^ (m + 2) / (Nat.factorial (m + 2) : ℝ)
      have hB0 : B 0 = 0 := by simp [B, zero_pow (Nat.succ_ne_zero (m + 1))]
      have hBderiv : ∀ t : ℝ, HasDerivAt B (L * t ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) t := by
        intro t
        have h1 := hasDerivAt_taylor_term L (m + 1) t
        have hfun : B = (fun s : ℝ => s ^ (m + 2) * L / (Nat.factorial (m + 2) : ℝ)) := by
          ext s; simp only [B]; ring
        rw [hfun]
        convert h1 using 1
        ring
      have hBdiff : Differentiable ℝ B := fun t => (hBderiv t).differentiableAt
      have hmono_sub : MonotoneOn (fun t => B t - R t) (Set.Icc 0 θ) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
        · exact (hBdiff.sub hRdiff).continuous.continuousOn
        · exact (hBdiff.sub hRdiff).differentiableOn
        · intro t ht
          have ht' : t ∈ Set.Icc 0 θ := interior_subset ht
          have htu : t ∈ Set.uIcc 0 θ := by rwa [Set.uIcc_of_le hθ]
          have hd : deriv (fun s => B s - R s) t =
              L * t ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) - R' t :=
            ((hBderiv t).sub (hRderiv t)).deriv
          rw [hd]
          have hb := hR'bound t htu
          rw [abs_of_nonneg ht'.1] at hb
          linarith [(abs_le.mp hb).2]
      have hmono_add : MonotoneOn (fun t => B t + R t) (Set.Icc 0 θ) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
        · exact (hBdiff.add hRdiff).continuous.continuousOn
        · exact (hBdiff.add hRdiff).differentiableOn
        · intro t ht
          have ht' : t ∈ Set.Icc 0 θ := interior_subset ht
          have htu : t ∈ Set.uIcc 0 θ := by rwa [Set.uIcc_of_le hθ]
          have hd : deriv (fun s => B s + R s) t =
              L * t ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) + R' t :=
            ((hBderiv t).add (hRderiv t)).deriv
          rw [hd]
          have hb := hR'bound t htu
          rw [abs_of_nonneg ht'.1] at hb
          linarith [(abs_le.mp hb).1]
      have h1 := hmono_sub (Set.left_mem_Icc.mpr hθ) (Set.right_mem_Icc.mpr hθ) hθ
      have h2 := hmono_add (Set.left_mem_Icc.mpr hθ) (Set.right_mem_Icc.mpr hθ) hθ
      dsimp only at h1 h2
      rw [hB0, hR0, sub_zero] at h1
      rw [hB0, hR0, add_zero] at h2
      rw [abs_of_nonneg hθ]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · let B : ℝ → ℝ := fun t => L * (-t) ^ (m + 2) / (Nat.factorial (m + 2) : ℝ)
      have hB0 : B 0 = 0 := by simp [B, zero_pow (Nat.succ_ne_zero (m + 1))]
      have hBderiv : ∀ t : ℝ,
          HasDerivAt B (-(L * (-t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) t := by
        intro t
        have h1 : HasDerivAt (fun s : ℝ => (-s) ^ (m + 2) * L / (Nat.factorial (m + 2) : ℝ))
            (((-t) ^ (m + 1) * L / (Nat.factorial (m + 1) : ℝ)) * -1) t :=
          (hasDerivAt_taylor_term L (m + 1) (-t)).comp t (hasDerivAt_neg t)
        have hfun : B = (fun s : ℝ => (-s) ^ (m + 2) * L / (Nat.factorial (m + 2) : ℝ)) := by
          ext s; simp only [B]; ring
        have hval : ((-t) ^ (m + 1) * L / (Nat.factorial (m + 1) : ℝ)) * -1 =
            -(L * (-t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by ring
        rw [hfun, ← hval]
        exact h1
      have hBdiff : Differentiable ℝ B := fun t => (hBderiv t).differentiableAt
      have hanti_sub : AntitoneOn (fun t => B t - R t) (Set.Icc θ 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc θ 0)
        · exact (hBdiff.sub hRdiff).continuous.continuousOn
        · exact (hBdiff.sub hRdiff).differentiableOn
        · intro t ht
          have ht' : t ∈ Set.Icc θ 0 := interior_subset ht
          have htu : t ∈ Set.uIcc 0 θ := by rwa [Set.uIcc_of_ge hθ]
          have hd : deriv (fun s => B s - R s) t =
              -(L * (-t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) - R' t :=
            ((hBderiv t).sub (hRderiv t)).deriv
          rw [hd]
          have hb := hR'bound t htu
          rw [abs_of_nonpos ht'.2] at hb
          linarith [(abs_le.mp hb).1]
      have hanti_add : AntitoneOn (fun t => B t + R t) (Set.Icc θ 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc θ 0)
        · exact (hBdiff.add hRdiff).continuous.continuousOn
        · exact (hBdiff.add hRdiff).differentiableOn
        · intro t ht
          have ht' : t ∈ Set.Icc θ 0 := interior_subset ht
          have htu : t ∈ Set.uIcc 0 θ := by rwa [Set.uIcc_of_ge hθ]
          have hd : deriv (fun s => B s + R s) t =
              -(L * (-t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) + R' t :=
            ((hBderiv t).add (hRderiv t)).deriv
          rw [hd]
          have hb := hR'bound t htu
          rw [abs_of_nonpos ht'.2] at hb
          linarith [(abs_le.mp hb).2]
      have h1 := hanti_sub (Set.left_mem_Icc.mpr hθ) (Set.right_mem_Icc.mpr hθ) hθ
      have h2 := hanti_add (Set.left_mem_Icc.mpr hθ) (Set.right_mem_Icc.mpr hθ) hθ
      dsimp only at h1 h2
      rw [hB0, hR0, sub_zero] at h1
      rw [hB0, hR0, add_zero] at h2
      rw [abs_of_nonpos hθ]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem solution (g : ℝ → ℝ) (p : ℕ) (L θ : ℝ) (hL : 0 < L)
    (hdiff : ∀ k ≤ p, Differentiable ℝ (iteratedDeriv k g))
    (hlip : HasLipDerivOn p L g (Set.uIcc 0 θ)) :
    ∀ q ≤ p, |(∑ i ∈ Finset.range (p - q + 1),
        θ ^ i * iteratedDeriv (q + i) g 0 / (Nat.factorial i : ℝ)) - iteratedDeriv q g θ| ≤
      L * |θ| ^ (1 + p - q) / (Nat.factorial (1 + p - q) : ℝ) := by
  intro q hq
  have hdiff' : ∀ k ≤ p - q, Differentiable ℝ (iteratedDeriv k (iteratedDeriv q g)) := by
    intro k hk
    rw [iteratedDeriv_comp_iteratedDeriv]
    exact hdiff (k + q) (by omega)
  have hlip' : HasLipDerivOn (p - q) L (iteratedDeriv q g) (Set.uIcc 0 θ) := by
    intro θ₁ θ₂ hle hsub
    rw [iteratedDeriv_comp_iteratedDeriv, Nat.sub_add_cancel hq]
    exact hlip θ₁ θ₂ hle hsub
  have hmain := taylor_eq_4_zero (p - q) L hL (iteratedDeriv q g) hdiff' θ hlip'
  have hidx : p - q + 1 = 1 + p - q := by omega
  rw [← hidx]
  convert hmain using 2
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_comp_iteratedDeriv, add_comm]
