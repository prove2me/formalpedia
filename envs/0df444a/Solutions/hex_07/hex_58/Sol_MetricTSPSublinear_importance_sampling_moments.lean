-- Prove2me | solution 1 for MetricTSPSublinear.importance_sampling_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:42:23.210693+00:00
-- url     : https://prove2.me/submissions/e63a832b-6044-4f6c-950e-63b5e2c391d3

import Mathlib

theorem solution (N s : ℕ) (hs : 0 < s) (x b : Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hxb : ∀ i, x i ≤ b i) (hb : ∀ i, 0 < b i) :
    let B := ∑ i, b i
    let p : Fin N → ℝ := fun i => b i / B
    (∀ i, 0 ≤ x i / p i ∧ x i / p i ≤ B) ∧
    ∑ i, p i * (x i / p i) = ∑ i, x i ∧
    ∑ i, p i * (x i / p i) ^ 2 ≤ B * ∑ i, x i ∧
    ∑ I : Fin s → Fin N, (∏ j, p (I j)) * ((1 / (s : ℝ)) * ∑ j, x (I j) / p (I j)) = ∑ i, x i := by
  intro B p
  have hBi : ∀ i, b i ≤ B := fun i =>
    Finset.single_le_sum (fun j _ => (hb j).le) (Finset.mem_univ i)
  have hBpos : ∀ i : Fin N, 0 < B := fun i => lt_of_lt_of_le (hb i) (hBi i)
  have hp : ∀ i, 0 < p i := fun i => div_pos (hb i) (hBpos i)
  have hval : ∀ i, x i / p i = x i * B / b i := by
    intro i; simp only [p]; field_simp
  have hbound : ∀ i, 0 ≤ x i / p i ∧ x i / p i ≤ B := by
    intro i
    refine ⟨div_nonneg (hx i) (hp i).le, ?_⟩
    rw [hval, div_le_iff₀ (hb i)]
    have := hBpos i
    nlinarith [hxb i]
  have hmean : ∀ i, p i * (x i / p i) = x i := fun i => mul_div_cancel₀ _ (hp i).ne'
  refine ⟨hbound, Finset.sum_congr rfl (fun i _ => hmean i), ?_, ?_⟩
  · calc ∑ i, p i * (x i / p i) ^ 2 = ∑ i, x i * (x i / p i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [sq, ← mul_assoc, hmean]
      _ ≤ ∑ i, x i * B := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hbound i).2 (hx i))
      _ = B * ∑ i, x i := by rw [← Finset.sum_mul, mul_comm]
  · rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨i₀⟩⟩
    · have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
      have : IsEmpty (Fin s → Fin N) := isEmpty_fun.mpr ⟨inferInstance, hN⟩
      simp
    have hpsum : ∑ i, p i = 1 := by
      simp only [p, ← Finset.sum_div]
      exact div_self (hBpos i₀).ne'
    set f : Fin N → ℝ := fun i => x i / p i with hf
    have hj : ∀ j : Fin s, ∑ I : Fin s → Fin N, (∏ k, p (I k)) * f (I j) = ∑ i, x i := by
      intro j
      set g : Fin s → Fin N → ℝ := fun k i => if k = j then p i * f i else p i with hg
      have h1 : ∀ I : Fin s → Fin N, (∏ k, p (I k)) * f (I j) = ∏ k, g k (I k) := by
        intro I
        have : ∀ k, g k (I k) = p (I k) * (if k = j then f (I k) else 1) := by
          intro k; simp only [hg]; split_ifs <;> simp
        rw [Finset.prod_congr rfl (fun k _ => this k), Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_ite_eq']; simp
      rw [Finset.sum_congr rfl (fun I _ => h1 I), ← Fintype.prod_sum]
      have h2 : ∀ k, ∑ i, g k i = if k = j then ∑ i, x i else 1 := by
        intro k
        simp only [hg]
        split_ifs
        · exact Finset.sum_congr rfl (fun i _ => hmean i)
        · exact hpsum
      rw [Finset.prod_congr rfl (fun k _ => h2 k), Finset.prod_ite_eq']; simp
    calc ∑ I : Fin s → Fin N, (∏ j, p (I j)) * ((1 / (s : ℝ)) * ∑ j, x (I j) / p (I j))
        = (1 / (s : ℝ)) * ∑ j : Fin s, ∑ I : Fin s → Fin N, (∏ k, p (I k)) * f (I j) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun I _ => ?_))
          simp only [hf]
          ring
      _ = ∑ i, x i := by
          rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
          field_simp
