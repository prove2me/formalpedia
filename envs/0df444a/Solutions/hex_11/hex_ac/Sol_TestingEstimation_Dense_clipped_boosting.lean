-- Prove2me | solution 1 for TestingEstimation.Dense.clipped_boosting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:45:31.160327+00:00
-- url     : https://prove2.me/submissions/b37add7a-6d9d-493e-a211-8fb86ac91037

import Definitions.hex_2f.hex_71.Def_TestingEstimation_Dense_Objective

open TestingEstimation.Dense

namespace FCBoost

noncomputable def cl (u : ℝ) : ℝ := min 1 (max 0 u)

lemma cl_mem (u : ℝ) : 0 ≤ cl u ∧ cl u ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

lemma proj (u h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) : (h - cl u) * (u - cl u) ≤ 0 := by
  unfold cl
  rcases le_total u 0 with hu | hu
  · rw [max_eq_left hu, min_eq_right (by norm_num : (0:ℝ) ≤ 1)]; nlinarith
  · rcases le_total u 1 with hu1 | hu1
    · rw [max_eq_right hu, min_eq_right hu1]; simp
    · rw [max_eq_right hu, min_eq_left hu1]; nlinarith

noncomputable def psi (u : ℝ) : ℝ := cl u * u - cl u ^ 2 / 2

lemma psi_ge (u h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) : h * u - h ^ 2 / 2 ≤ psi u := by
  unfold psi
  have := proj u h h0 h1
  nlinarith [sq_nonneg (cl u - h)]

lemma psi_step (u r : ℝ) : psi (u + r) ≤ psi u + r * cl u + r ^ 2 / 2 := by
  have hc := cl_mem (u + r)
  have := proj u (cl (u + r)) hc.1 hc.2
  unfold psi
  nlinarith [sq_nonneg (cl u - cl (u + r) + r)]

lemma clip_val (u : ℝ) : ((clip u : UnitWeight) : ℝ) = cl u := rfl

lemma mean_le_mean {α : Type*} [Fintype α] (f g : α → ℝ) (h : ∀ a, f a ≤ g a) :
    mean f ≤ mean g := by
  unfold mean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum (fun a _ => h a)

lemma mean_nonneg' {α : Type*} [Fintype α] (f : α → ℝ) (h : ∀ a, 0 ≤ f a) :
    0 ≤ mean f := by
  unfold mean
  exact div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (Nat.cast_nonneg _)

lemma mean_add' {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  unfold mean; rw [Finset.sum_add_distrib, add_div]

lemma mean_smul' {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    mean (fun a => c * f a) = c * mean f := by
  unfold mean; rw [← Finset.mul_sum, mul_div_assoc]

lemma mean_const_le {α : Type*} [Fintype α] (c : ℝ) (hc : 0 ≤ c) :
    mean (fun _ : α => c) ≤ c := by
  unfold mean
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rcases (Nat.cast_nonneg (Fintype.card α) : (0:ℝ) ≤ _).eq_or_lt with h | h
  · rw [← h]; simp [hc]
  · rw [mul_comm, mul_div_assoc, div_self h.ne']; simp

section
variable {n : ℕ}

noncomputable def Phi (H : WGraph n) (Q : PairFunction n) : ℝ :=
  mean (fun e => psi (Q e) - Q e * (H e : ℝ) + (H e : ℝ) ^ 2 / 2)

lemma Phi_nonneg (H : WGraph n) (Q : PairFunction n) : 0 ≤ Phi H Q := by
  apply mean_nonneg'
  intro e
  have h := (H e).property
  have := psi_ge (Q e) (H e) h.1 h.2
  linarith

lemma Phi_init (H G : WGraph n) : Phi H (fun e => (G e : ℝ)) ≤ 1 / 2 := by
  unfold Phi
  refine le_trans (mean_le_mean _ (fun _ => (1:ℝ)/2) ?_) (mean_const_le _ (by norm_num))
  intro e
  have hg := (G e).property
  have hh := (H e).property
  have hcl : cl (G e : ℝ) = G e := by
    unfold cl; rw [max_eq_right hg.1, min_eq_right hg.2]
  unfold psi; rw [hcl]
  nlinarith [hg.1, hg.2, hh.1, hh.2]

lemma Phi_step (H : WGraph n) (Q B : PairFunction n) (γ : ℝ)
    (hB : ∀ e, -1 ≤ B e ∧ B e ≤ 1) :
    Phi H (fun e => Q e + γ * B e) ≤
      Phi H Q - γ * TestingEstimation.Dense.inner (fun e => (H e : ℝ) - cl (Q e)) B + γ ^ 2 / 2 := by
  have key : ∀ e, psi (Q e + γ * B e) - (Q e + γ * B e) * (H e : ℝ) + (H e : ℝ) ^ 2 / 2 ≤
      (psi (Q e) - Q e * (H e : ℝ) + (H e : ℝ) ^ 2 / 2) +
        (-γ) * (((H e : ℝ) - cl (Q e)) * B e) + γ ^ 2 / 2 := by
    intro e
    have h1 := psi_step (Q e) (γ * B e)
    have hb2 : B e ^ 2 ≤ 1 := by nlinarith [hB e]
    have : (γ * B e) ^ 2 ≤ γ ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg γ]
    nlinarith
  unfold Phi
  refine le_trans (mean_le_mean _ _ key) ?_
  rw [mean_add', mean_add', mean_smul']
  have := mean_const_le (α := Edge n) (γ ^ 2 / 2) (by positivity)
  unfold TestingEstimation.Dense.inner
  linarith

noncomputable def Qof (G : WGraph n) (γ : ℝ) {t : ℕ} (B : Fin t → PairFunction n) :
    PairFunction n := fun e => (G e : ℝ) + γ * ∑ j, B j e

lemma values_boosted (G : WGraph n) (γ : ℝ) {t : ℕ} (B : Fin t → PairFunction n) :
    values (boosted G γ B) = fun e => cl (Qof G γ B e) := rfl

lemma Qof_snoc (G : WGraph n) (γ : ℝ) {t : ℕ} (B : Fin t → PairFunction n)
    (b : PairFunction n) :
    Qof G γ (Fin.snoc B b : Fin (t+1) → PairFunction n) = fun e => Qof G γ B e + γ * b e := by
  funext e
  unfold Qof
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

lemma Qof_zero (G : WGraph n) (γ : ℝ) (B : Fin 0 → PairFunction n) :
    Qof G γ B = fun e => (G e : ℝ) := by
  funext e; simp [Qof]

end

open Classical in
theorem main {n : ℕ} (T : Finset (PairFunction n)) (hT : T.Nonempty)
    (hbounded : ∀ A ∈ T, ∀ e, -1 ≤ A e ∧ A e ≤ 1)
    (G H : WGraph n) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ t : ℕ, (t:ℝ) < (γ^2)⁻¹ ∧ ∃ B : Fin t → PairFunction n,
      (∀ j, B j ∈ T ∨ -B j ∈ T) ∧
      correlation T (values H - values (boosted G γ B)) ≤ γ := by

  have step : ∀ {t : ℕ} (B : Fin t → PairFunction n),
      ¬ correlation T (values H - values (boosted G γ B)) ≤ γ →
      ∃ b : PairFunction n, (b ∈ T ∨ -b ∈ T) ∧
        Phi H (Qof G γ (Fin.snoc B b : Fin (t+1) → PairFunction n)) <
          Phi H (Qof G γ B) - γ ^ 2 / 2 := by
    intro t B hcorr
    have : ∃ A ∈ T, γ < |inner (values H - values (boosted G γ B)) A| := by
      by_contra hcon
      push Not at hcon
      apply hcorr
      unfold correlation
      apply csSup_le
      · obtain ⟨A, hA⟩ := hT
        exact ⟨_, A, hA, rfl⟩
      · rintro x ⟨A, hA, rfl⟩
        exact hcon A hA
    obtain ⟨A, hA, hlt⟩ := this
    have hR : (values H - values (boosted G γ B)) =
        fun e => (H e : ℝ) - cl (Qof G γ B e) := by
      rw [values_boosted]; rfl
    rw [hR] at hlt
    rcases le_or_gt 0 (TestingEstimation.Dense.inner (fun e => (H e : ℝ) - cl (Qof G γ B e)) A) with hpos | hneg
    · refine ⟨A, Or.inl hA, ?_⟩
      rw [abs_of_nonneg hpos] at hlt
      rw [Qof_snoc]
      have := Phi_step H (Qof G γ B) A γ (hbounded A hA)
      nlinarith
    · refine ⟨-A, Or.inr (by simpa using hA), ?_⟩
      rw [abs_of_neg hneg] at hlt
      rw [Qof_snoc]
      have hb : ∀ e, -1 ≤ (-A) e ∧ (-A) e ≤ 1 := by
        intro e; have := hbounded A hA e; simp only [Pi.neg_apply]; constructor <;> linarith
      have := Phi_step H (Qof G γ B) (-A) γ hb
      have hneg' : TestingEstimation.Dense.inner (fun e => (H e : ℝ) - cl (Qof G γ B e)) (-A) =
          - TestingEstimation.Dense.inner (fun e => (H e : ℝ) - cl (Qof G γ B e)) A := by
        unfold TestingEstimation.Dense.inner
        unfold mean
        rw [← neg_div, ← Finset.sum_neg_distrib]
        congr 1; apply Finset.sum_congr rfl; intro e _; simp only [Pi.neg_apply]; ring
      rw [hneg'] at this
      nlinarith

  have claim : ∀ t : ℕ, ∃ t' ≤ t, ∃ B : Fin t' → PairFunction n,
      (∀ j, B j ∈ T ∨ -B j ∈ T) ∧
      (correlation T (values H - values (boosted G γ B)) ≤ γ ∨
        (t' = t ∧ Phi H (Qof G γ B) + (t':ℝ) * (γ ^ 2 / 2) ≤
          Phi H (fun e => (G e : ℝ)))) := by
    intro t
    induction t with
    | zero =>
      refine ⟨0, le_refl _, Fin.elim0, fun j => j.elim0, Or.inr ⟨rfl, ?_⟩⟩
      rw [Qof_zero]; simp
    | succ t ih =>
      obtain ⟨t', ht', B, hB, h⟩ := ih
      rcases h with h | ⟨rfl, hΦ⟩
      · exact ⟨t', by omega, B, hB, Or.inl h⟩
      · by_cases hc : correlation T (values H - values (boosted G γ B)) ≤ γ
        · exact ⟨t', by omega, B, hB, Or.inl hc⟩
        · obtain ⟨b, hb, hlt⟩ := step B hc
          refine ⟨t' + 1, le_refl _, Fin.snoc B b, ?_, Or.inr ⟨rfl, ?_⟩⟩
          · intro j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simpa using hb
            · simpa using hB i
          · push_cast; nlinarith
  have hx : (0:ℝ) < (γ ^ 2)⁻¹ := by positivity
  set T0 := ⌈(γ ^ 2)⁻¹⌉₊ - 1 with hT0
  have hceil1 : 1 ≤ ⌈(γ ^ 2)⁻¹⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hT0lt : (T0 : ℝ) < (γ ^ 2)⁻¹ := by
    have := Nat.ceil_lt_add_one hx.le
    rw [hT0, Nat.cast_sub hceil1]; push_cast; linarith
  have hT0ge : 1 ≤ ((T0 : ℝ) + 1) * γ ^ 2 := by
    have h1 : ((T0:ℝ) + 1) = (⌈(γ ^ 2)⁻¹⌉₊ : ℝ) := by
      rw [hT0, Nat.cast_sub hceil1]; push_cast; ring
    rw [h1]
    have := Nat.le_ceil (γ ^ 2)⁻¹
    have hg2 : 0 < γ ^ 2 := by positivity
    calc (1:ℝ) = (γ ^ 2)⁻¹ * γ ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right this hg2.le
  obtain ⟨t', ht', B, hB, h⟩ := claim T0
  rcases h with h | ⟨rfl, hΦ⟩
  · refine ⟨t', lt_of_le_of_lt (by exact_mod_cast ht') hT0lt, B, hB, h⟩
  · by_cases hc : correlation T (values H - values (boosted G γ B)) ≤ γ
    · exact ⟨T0, hT0lt, B, hB, hc⟩
    · exfalso
      obtain ⟨b, -, hlt⟩ := step B hc
      have h0 := Phi_nonneg H (Qof G γ (Fin.snoc B b : Fin (T0+1) → PairFunction n))
      have hi := Phi_init H G
      nlinarith

end FCBoost

theorem solution {n : ℕ} (T : Finset (PairFunction n)) (hT : T.Nonempty)
    (hbounded : ∀ A ∈ T, ∀ e, -1 ≤ A e ∧ A e ≤ 1)
    (G H : WGraph n) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ t : ℕ, (t:ℝ) < (γ^2)⁻¹ ∧ ∃ B : Fin t → PairFunction n,
      (∀ j, B j ∈ T ∨ -B j ∈ T) ∧
      correlation T (values H - values (boosted G γ B)) ≤ γ :=
  FCBoost.main T hT hbounded G H γ hγ hγ'
