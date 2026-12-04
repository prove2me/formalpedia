-- Prove2me | solution 1 for OrderedExperts.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:09:01.17102+00:00
-- url     : https://prove2.me/submissions/7539ce2c-b75e-442b-ac38-b96563a30e6a

import Definitions.hex_c0.hex_37.Def_UnderstandingML_Online
open Finset

namespace OrderedExpertsAux

theorem exp_neg_le (z : ℝ) (hz : 0 ≤ z) : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hz
  have hA : 0 < 1 + z + z ^ 2 / 2 := by positivity
  have hE : 0 < Real.exp (-z) := Real.exp_pos _
  have h1 : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : Real.exp (-z) * (1 + z + z ^ 2 / 2) ≤ 1 := by
    calc Real.exp (-z) * (1 + z + z ^ 2 / 2) ≤ Real.exp (-z) * Real.exp z :=
          mul_le_mul_of_nonneg_left h hE.le
      _ = 1 := h1
  have h3 : 1 ≤ (1 - z + z ^ 2 / 2) * (1 + z + z ^ 2 / 2) := by
    nlinarith [sq_nonneg (z ^ 2)]
  exact le_of_mul_le_mul_right (h2.trans h3) hA

theorem pot {n : ℕ} (η : ℝ) (hη : 0 < η) (T : ℕ) (v : ℕ → Fin n → ℝ)
    (hv : ∀ t < T, ∀ i, 0 ≤ v t i) :
    ∀ t, t ≤ T → ∑ i : Fin n, Real.exp (-η * ∑ s ∈ Finset.range t, v s i) ≤
      n * Real.exp (-η * ∑ s ∈ Finset.range t, ∑ i, UnderstandingML.wmWeights η v s i * v s i +
        η ^ 2 / 2 * ∑ s ∈ Finset.range t, ∑ i, UnderstandingML.wmWeights η v s i * v s i ^ 2) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ,
        ∀ k, e k = Real.exp (-η * ∑ s ∈ Finset.range t, v s k) := ⟨_, fun _ => rfl⟩
    have hepos : ∀ k, 0 < e k := fun k => by rw [he]; exact Real.exp_pos _
    simp_rw [← he] at ih'
    obtain ⟨p, hp⟩ : ∃ p, p = ∑ i, UnderstandingML.wmWeights η v t i * v t i := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = ∑ i, UnderstandingML.wmWeights η v t i * v t i ^ 2 := ⟨_, rfl⟩
    have hg1 : (∑ k, e k) * p = ∑ k, e k * v t k := by
      rw [hp]
      simp only [UnderstandingML.wmWeights]
      simp_rw [← he]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      · have hW : 0 < ∑ k, e k :=
          Finset.sum_pos (fun k _ => hepos k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        field_simp
    have hg2 : (∑ k, e k) * q = ∑ k, e k * v t k ^ 2 := by
      rw [hq]
      simp only [UnderstandingML.wmWeights]
      simp_rw [← he]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      · have hW : 0 < ∑ k, e k :=
          Finset.sum_pos (fun k _ => hepos k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        field_simp
    have step : ∀ k, Real.exp (-η * ∑ s ∈ Finset.range (t + 1), v s k) ≤
        e k * (1 - η * v t k + η ^ 2 / 2 * v t k ^ 2) := by
      intro k
      rw [Finset.sum_range_succ, mul_add, Real.exp_add, ← he]
      have hvk := hv t (by omega) k
      have h2 := exp_neg_le (η * v t k) (mul_nonneg hη.le hvk)
      have e1 : -η * v t k = -(η * v t k) := by ring
      rw [e1]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (hepos k).le
    have hsplit : ∑ k, e k * (1 - η * v t k + η ^ 2 / 2 * v t k ^ 2) =
        (∑ k, e k) * (1 - η * p + η ^ 2 / 2 * q) := by
      have : ∑ k, e k * (1 - η * v t k + η ^ 2 / 2 * v t k ^ 2) =
          (∑ k, e k) - η * ∑ k, e k * v t k + η ^ 2 / 2 * ∑ k, e k * v t k ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [this, ← hg1, ← hg2]
      ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← hp, ← hq]
    calc ∑ k, Real.exp (-η * ∑ s ∈ Finset.range (t + 1), v s k)
        ≤ ∑ k, e k * (1 - η * v t k + η ^ 2 / 2 * v t k ^ 2) :=
          Finset.sum_le_sum fun k _ => step k
      _ = (∑ k, e k) * (1 - η * p + η ^ 2 / 2 * q) := hsplit
      _ ≤ (∑ k, e k) * Real.exp (-η * p + η ^ 2 / 2 * q) :=
          mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (-η * p + η ^ 2 / 2 * q)])
            (Finset.sum_nonneg fun k _ => (hepos k).le)
      _ ≤ (n * Real.exp (-η * ∑ s ∈ Finset.range t,
              ∑ i, UnderstandingML.wmWeights η v s i * v s i +
            η ^ 2 / 2 * ∑ s ∈ Finset.range t,
              ∑ i, UnderstandingML.wmWeights η v s i * v s i ^ 2)) *
            Real.exp (-η * p + η ^ 2 / 2 * q) :=
          mul_le_mul_of_nonneg_right ih' (Real.exp_pos _).le
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

end OrderedExpertsAux

theorem solution {n : ℕ} (η : ℝ) (hη : 0 < η) (T : ℕ) (v : ℕ → Fin n → ℝ)
    (hv : ∀ t < T, ∀ i, 0 ≤ v t i) (fstar : Fin n) :
    ∑ t ∈ range T, ∑ i, UnderstandingML.wmWeights η v t i * v t i -
        ∑ t ∈ range T, v t fstar ≤
      Real.log n / η +
        η / 2 * ∑ t ∈ range T, ∑ i, UnderstandingML.wmWeights η v t i * v t i ^ 2 := by
  have hn : 0 < n := Fin.pos fstar
  have hpot := OrderedExpertsAux.pot η hη T v hv T le_rfl
  have hsingle : Real.exp (-η * ∑ s ∈ Finset.range T, v s fstar) ≤
      ∑ k, Real.exp (-η * ∑ s ∈ Finset.range T, v s k) :=
    Finset.single_le_sum (f := fun k => Real.exp (-η * ∑ s ∈ Finset.range T, v s k))
      (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ fstar)
  have hnexp : (n : ℝ) = Real.exp (Real.log n) := by
    rw [Real.exp_log (by exact_mod_cast hn)]
  rw [hnexp, ← Real.exp_add] at hpot
  have h5 := Real.exp_le_exp.mp (hsingle.trans hpot)
  have e : η * (Real.log n / η +
      η / 2 * ∑ t ∈ range T, ∑ i, UnderstandingML.wmWeights η v t i * v t i ^ 2) =
      Real.log n +
        η ^ 2 / 2 * ∑ t ∈ range T, ∑ i, UnderstandingML.wmWeights η v t i * v t i ^ 2 := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hη
  rw [mul_sub, e]
  linarith
