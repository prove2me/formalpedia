-- Prove2me | solution 1 for ColorfulSteinitz.chobanyan_transference
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:58:48.776016+00:00
-- url     : https://prove2.me/submissions/b73beea2-bc83-4daf-a2f4-5ef899afabf4

import Mathlib

namespace CHO

open Finset

noncomputable def Phi {E : Type} [NormedAddCommGroup E] {n : ℕ} (a : Fin n → E)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, by simp⟩
    (fun m => ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a (σ i)‖)

lemma le_Phi {E : Type} [NormedAddCommGroup E] {n : ℕ} (a : Fin n → E)
    (σ : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n) :
    ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a (σ i)‖ ≤ Phi a σ :=
  Finset.le_sup' (f := fun m =>
    ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a (σ i)‖)
    (by simp; omega)

lemma Phi_le {E : Type} [NormedAddCommGroup E] {n : ℕ} (a : Fin n → E)
    (σ : Equiv.Perm (Fin n)) (c : ℝ)
    (h : ∀ m : ℕ, m ≤ n →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a (σ i)‖ ≤ c) :
    Phi a σ ≤ c :=
  Finset.sup'_le _ _ (fun m hm => h m (by simp at hm; omega))

noncomputable def key {n : ℕ} (ε : Fin n → ℝ) (j : Fin n) : ℕ :=
  if ε j = 1 then (j : ℕ) else 2 * n - 1 - j

lemma key_injective {n : ℕ} (ε : Fin n → ℝ) : Function.Injective (key ε) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  unfold key at h
  apply Fin.ext
  split_ifs at h <;> omega

lemma initial_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : Fin n → E) (hsum : ∑ i, b i = 0) (U V : ℝ)
    (hU : ∀ m : ℕ, m ≤ n →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), b i‖ ≤ U)
    (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hW : ∀ m : ℕ, m ≤ n →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), ε i • b i‖ ≤ V)
    (K : ℕ) :
    ‖∑ j ∈ Finset.univ.filter (fun j => key ε j < K), b j‖ ≤ (U + V) / 2 := by
  by_cases hK : K ≤ n
  · have heq : ∑ j ∈ Finset.univ.filter (fun j => key ε j < K), b j =
        (1 / 2 : ℝ) • (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < K), b i +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < K), ε i • b i) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
        Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj := j.isLt
      rcases hε j with h | h
      · have hk : key ε j = j := by simp [key, h]
        by_cases hjK : (j : ℕ) < K
        · rw [if_pos (by omega), if_pos hjK, if_pos hjK, h]; module
        · rw [if_neg (by omega), if_neg hjK, if_neg hjK]; simp
      · have hk : key ε j = 2 * n - 1 - j := by simp [key, h]; norm_num
        by_cases hjK : (j : ℕ) < K
        · rw [if_neg (by omega), if_pos hjK, if_pos hjK, h]; module
        · rw [if_neg (by omega), if_neg hjK, if_neg hjK]; simp
    rw [heq, norm_smul]
    have h1 := hU K hK
    have h2 := hW K hK
    have h3 := norm_add_le (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < K), b i)
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < K), ε i • b i)
    have : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [this]
    linarith
  · push Not at hK
    set t := 2 * n - K with ht
    have htn : t ≤ n := by omega
    have heq : ∑ j ∈ Finset.univ.filter (fun j => key ε j < K), b j =
        ∑ j, b j - (1 / 2 : ℝ) • (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < t), b i -
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < t), ε i • b i) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
        Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj := j.isLt
      rcases hε j with h | h
      · have hk : key ε j = j := by simp [key, h]
        by_cases hjK : (j : ℕ) < t
        · rw [if_pos (by omega), if_pos hjK, if_pos hjK, h]; module
        · rw [if_pos (by omega), if_neg hjK, if_neg hjK]; simp
      · have hk : key ε j = 2 * n - 1 - j := by simp [key, h]; norm_num
        by_cases hjK : (j : ℕ) < t
        · rw [if_neg (by omega), if_pos hjK, if_pos hjK, h]; module
        · rw [if_pos (by omega), if_neg hjK, if_neg hjK]; simp
    rw [heq, hsum, zero_sub, norm_neg, norm_smul]
    have h1 := hU t htn
    have h2 := hW t htn
    have h3 := norm_sub_le (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < t), b i)
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < t), ε i • b i)
    have : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [this]
    linarith

lemma reorder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : Fin n → E) (hsum : ∑ i, b i = 0) (U V : ℝ)
    (hU : ∀ m : ℕ, m ≤ n →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), b i‖ ≤ U)
    (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hW : ∀ m : ℕ, m ≤ n →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), ε i • b i‖ ≤ V) :
    ∃ τ : Equiv.Perm (Fin n), ∀ m : ℕ, m ≤ n →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), b (τ i)‖ ≤ (U + V) / 2 := by
  set τ := Tuple.sort (key ε) with hτ
  have hsm : StrictMono (key ε ∘ τ) :=
    (Tuple.monotone_sort (key ε)).strictMono_of_injective
      ((key_injective ε).comp τ.injective)
  refine ⟨τ, fun m hm => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ i : Fin n, (i : ℕ) < m ↔ key ε (τ i) < K := by
    rcases Nat.lt_or_ge m n with hmn | hmn
    · refine ⟨key ε (τ ⟨m, hmn⟩), fun i => ?_⟩
      have := hsm.lt_iff_lt (a := i) (b := ⟨m, hmn⟩)
      simp only [Function.comp] at this
      rw [this, Fin.lt_def]
    · refine ⟨2 * n, fun i => ?_⟩
      have hi := i.isLt
      have : key ε (τ i) < 2 * n := by
        have := (τ i).isLt
        unfold key; split_ifs <;> omega
      constructor
      · intro _; exact this
      · intro _; omega
  have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), b (τ i) =
      ∑ j ∈ Finset.univ.filter (fun j => key ε j < K), b j :=
    Finset.sum_equiv τ (fun i => by simp [hK i]) (fun i _ => rfl)
  rw [heq]
  exact initial_bound b hsum U V hU ε hε hW K

end CHO

theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (a : Fin n → E) (L V : ℝ) (hL : ∀ i, ‖a i‖ ≤ L) (hsum : ∑ i, a i = 0)
    (hV : ∀ (N : ℕ) (w : Fin N → E), (∀ i, ‖w i‖ ≤ L) →
      ∃ ε : Fin N → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ m : ℕ, m ≤ N →
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < m), ε i • w i‖ ≤ V) :
    ∃ σ : Equiv.Perm (Fin n), ∀ m : ℕ, m ≤ n →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a (σ i)‖ ≤ V := by
  classical
  obtain ⟨σ, -, hσ⟩ := Finset.exists_min_image Finset.univ (CHO.Phi a) Finset.univ_nonempty
  refine ⟨σ, fun m hm => (CHO.le_Phi a σ m hm).trans ?_⟩
  set b : Fin n → E := fun i => a (σ i) with hb
  have hbsum : ∑ i, b i = 0 := by
    rw [hb, Equiv.sum_comp σ a]; exact hsum
  obtain ⟨ε, hε, hW⟩ := hV n b (fun i => hL _)
  obtain ⟨τ, hτ⟩ := CHO.reorder b hbsum (CHO.Phi a σ) V
    (fun m hm => CHO.le_Phi a σ m hm) ε hε hW
  have h1 : CHO.Phi a (τ.trans σ) ≤ (CHO.Phi a σ + V) / 2 :=
    CHO.Phi_le a _ _ (fun m hm => by simpa [Equiv.trans_apply, hb] using hτ m hm)
  have h2 := hσ (τ.trans σ) (Finset.mem_univ _)
  linarith
