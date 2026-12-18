-- Prove2me | solution 1 for ReputationExit.proposition_B1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:42:55.160999+00:00
-- url     : https://prove2.me/submissions/0f842056-8094-4f85-9d5b-6326db3b24c6

import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted

set_option autoImplicit false

open Set Filter Topology

namespace ReputationExit.PatienceAux

/-- `ψ_{d,d'}(y) = log((1-dy)/(1-d'y))`. -/
noncomputable def psi (d d' y : ℝ) : ℝ := Real.log ((1 - d * y) / (1 - d' * y))

lemma psi_sub_lower {ξ d d' y₁ y₂ : ℝ} (hξ : 0 < ξ) (hd : 0 < d) (hdd : d < d') (hd' : d' < 1)
    (hy₁ : 0 ≤ y₁) (hy₁' : y₁ ≤ 1 - ξ) (hy₂ : 0 ≤ y₂) (hy₂' : y₂ ≤ 1 - ξ) (h12 : y₁ ≤ y₂) :
    (d' - d) * (y₂ - y₁) ≤ psi d d' y₂ - psi d d' y₁ := by
  have a1 : 0 < 1 - d * y₁ := by nlinarith
  have a2 : 0 < 1 - d * y₂ := by nlinarith
  have b1 : 0 < 1 - d' * y₁ := by nlinarith
  have b2 : 0 < 1 - d' * y₂ := by nlinarith
  unfold psi
  rw [← Real.log_div (by positivity) (by positivity)]
  set Q := (1 - d * y₂) / (1 - d' * y₂) / ((1 - d * y₁) / (1 - d' * y₁)) with hQ
  have hQpos : 0 < Q := by positivity
  have key : 1 - 1 / Q = (d' - d) * (y₂ - y₁) / ((1 - d * y₂) * (1 - d' * y₁)) := by
    have e : (d' - d) * (y₂ - y₁) = (1 - d * y₂) * (1 - d' * y₁) - (1 - d' * y₂) * (1 - d * y₁) := by
      ring
    rw [e, hQ]
    generalize 1 - d * y₂ = A2 at *
    generalize 1 - d * y₁ = A1 at *
    generalize 1 - d' * y₂ = B2 at *
    generalize 1 - d' * y₁ = B1 at *
    field_simp
  have hlog : 1 - 1 / Q ≤ Real.log Q := by
    have := Real.add_one_le_exp (-Real.log Q)
    rw [Real.exp_neg, Real.exp_log hQpos] at this
    have : 1 / Q = Q⁻¹ := one_div Q
    linarith
  rw [key] at hlog
  refine le_trans ?_ hlog
  have hnum : 0 ≤ (d' - d) * (y₂ - y₁) := mul_nonneg (by linarith) (by linarith)
  have hden : (1 - d * y₂) * (1 - d' * y₁) ≤ 1 := by
    have : 1 - d * y₂ ≤ 1 := by nlinarith
    have : 1 - d' * y₁ ≤ 1 := by nlinarith
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma psi_sub_upper {ξ d d' y₁ y₂ : ℝ} (hξ : 0 < ξ) (hd : 0 < d) (hdd : d < d') (hd' : d' < 1)
    (hy₁ : 0 ≤ y₁) (hy₁' : y₁ ≤ 1 - ξ) (hy₂ : 0 ≤ y₂) (hy₂' : y₂ ≤ 1 - ξ) (h12 : y₁ ≤ y₂) :
    psi d d' y₂ - psi d d' y₁ ≤ (d' - d) * (y₂ - y₁) / ξ ^ 2 := by
  have a1 : 0 < 1 - d * y₁ := by nlinarith
  have a2 : 0 < 1 - d * y₂ := by nlinarith
  have b1 : 0 < 1 - d' * y₁ := by nlinarith
  have b2 : 0 < 1 - d' * y₂ := by nlinarith
  unfold psi
  rw [← Real.log_div (by positivity) (by positivity)]
  set Q := (1 - d * y₂) / (1 - d' * y₂) / ((1 - d * y₁) / (1 - d' * y₁)) with hQ
  have hQpos : 0 < Q := by positivity
  have key : Q - 1 = (d' - d) * (y₂ - y₁) / ((1 - d' * y₂) * (1 - d * y₁)) := by
    have e : (d' - d) * (y₂ - y₁) = (1 - d * y₂) * (1 - d' * y₁) - (1 - d' * y₂) * (1 - d * y₁) := by
      ring
    rw [e, hQ]
    generalize 1 - d * y₂ = A2 at *
    generalize 1 - d * y₁ = A1 at *
    generalize 1 - d' * y₂ = B2 at *
    generalize 1 - d' * y₁ = B1 at *
    field_simp
  have hlog : Real.log Q ≤ Q - 1 := Real.log_le_sub_one_of_pos hQpos
  rw [key] at hlog
  refine le_trans hlog ?_
  have hnum : 0 ≤ (d' - d) * (y₂ - y₁) := mul_nonneg (by linarith) (by linarith)
  have hden : ξ ^ 2 ≤ (1 - d' * y₂) * (1 - d * y₁) := by
    have e1 : ξ ≤ 1 - d' * y₂ := by nlinarith
    have e2 : ξ ≤ 1 - d * y₁ := by nlinarith
    have : ξ ^ 2 = ξ * ξ := by ring
    rw [this]; exact mul_le_mul e1 e2 hξ.le (by linarith)
  exact div_le_div_of_nonneg_left hnum (by positivity) hden

section Env
variable {R Y : Type*} (E : Env R Y) (ξ : ℝ) (a : ℝ → E.C → R)

/-- Standing bounds used: survival in `[0, 1-ξ]`, survival-weighted payoff nonnegative,
and `a δ c` a minimizing Nash reply. -/
structure Hyp : Prop where
  hξ : 0 < ξ
  surv_nonneg : ∀ r c, 0 ≤ E.surv r c
  surv_le : ∀ r c, E.surv r c ≤ 1 - ξ
  pay_nonneg : ∀ r c, 0 ≤ E.pay r c
  mem : ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ c, a δ c ∈ E.resp (PMF.pure c)
  min : ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ c, ∀ r ∈ E.resp (PMF.pure c),
    E.repeatedValue δ (a δ c) c ≤ E.repeatedValue δ r c

variable {E ξ a}

/-- `w c δ`: the repeated value of the minimizing reply. -/
noncomputable def w (c : E.C) (δ : ℝ) : ℝ := E.repeatedValue δ (a δ c) c
/-- `F c δ = f*_δ(c)`. -/
noncomputable def F (c : E.C) (δ : ℝ) : ℝ := E.surv (a δ c) c

lemma one_sub_pos (H : Hyp E ξ a) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (r : R) (c : E.C) :
    ξ ≤ 1 - δ * E.surv r c := by
  have h0 := H.surv_nonneg r c
  have h1 := H.surv_le r c
  nlinarith [hδ.1, hδ.2]

lemma lowerResp_eq (H : Hyp E ξ a) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (c : E.C) :
    E.lowerResp δ c = w (a := a) c δ := by
  unfold Env.lowerResp w
  apply IsLeast.csInf_eq
  refine ⟨⟨a δ c, H.mem δ hδ c, rfl⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact H.min δ hδ c r hr

lemma w_nonneg (H : Hyp E ξ a) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (c : E.C) :
    0 ≤ w (a := a) c δ := by
  unfold w Env.repeatedValue
  exact div_nonneg (H.pay_nonneg _ _) (le_trans H.hξ.le (one_sub_pos H hδ _ _))

lemma w_mul (H : Hyp E ξ a) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (c : E.C) :
    w (a := a) c δ * (1 - δ * F (a := a) c δ) = E.pay (a δ c) c := by
  unfold w F Env.repeatedValue
  have := lt_of_lt_of_le H.hξ (one_sub_pos H hδ (a δ c) c)
  field_simp

lemma two_point_i (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1)
    (c : E.C) : w (a := a) c d * (1 - d * F (a := a) c d') ≤ w (a := a) c d' * (1 - d' * F (a := a) c d') := by
  rw [w_mul H hd' c]
  have hpos := lt_of_lt_of_le H.hξ (one_sub_pos H hd (a d' c) c)
  have := H.min d hd c (a d' c) (H.mem d' hd' c)
  unfold w F
  unfold Env.repeatedValue at this ⊢
  rwa [le_div_iff₀ hpos] at this

lemma two_point_ii (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1)
    (c : E.C) : w (a := a) c d' * (1 - d' * F (a := a) c d) ≤ w (a := a) c d * (1 - d * F (a := a) c d) :=
  two_point_i H hd' hd c

lemma pos_of_pos (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1)
    (c : E.C) (h : 0 < w (a := a) c d) : 0 < w (a := a) c d' := by
  have h1 := two_point_i H hd hd' c
  have e1 := lt_of_lt_of_le H.hξ (one_sub_pos H hd (a d' c) c)
  have e2 := lt_of_lt_of_le H.hξ (one_sub_pos H hd' (a d' c) c)
  have : 0 < w (a := a) c d * (1 - d * F (a := a) c d') := mul_pos h e1
  by_contra hc
  push Not at hc
  have := mul_nonpos_of_nonpos_of_nonneg hc e2.le
  unfold F at *
  linarith

lemma F_anti (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1)
    (hlt : d < d') (c : E.C) (h : 0 < w (a := a) c d) : F (a := a) c d' ≤ F (a := a) c d := by
  have h' := pos_of_pos H hd hd' c h
  have h1 := two_point_i H hd hd' c
  have h2 := two_point_ii H hd hd' c
  have m := mul_le_mul h1 h2 (by
      have := lt_of_lt_of_le H.hξ (one_sub_pos H hd' (a d c) c)
      exact mul_nonneg h'.le this.le) (by
      have := lt_of_lt_of_le H.hξ (one_sub_pos H hd' (a d' c) c)
      exact mul_nonneg h'.le this.le)
  have hww : 0 < w (a := a) c d * w (a := a) c d' := mul_pos h h'
  have key : (w (a := a) c d * w (a := a) c d') * ((1 - d * F (a := a) c d') * (1 - d' * F (a := a) c d)) ≤
      (w (a := a) c d * w (a := a) c d') * ((1 - d' * F (a := a) c d') * (1 - d * F (a := a) c d)) := by
    nlinarith [m]
  have key2 := le_of_mul_le_mul_left key hww
  nlinarith

lemma F_mem (H : Hyp E ξ a) (c : E.C) (δ : ℝ) : 0 ≤ F (a := a) c δ ∧ F (a := a) c δ ≤ 1 - ξ :=
  ⟨H.surv_nonneg _ _, H.surv_le _ _⟩

lemma log_step_lower (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hd' : d' ∈ Ioo (0 : ℝ) 1) (c : E.C) (h : 0 < w (a := a) c d) :
    psi d d' (F (a := a) c d') ≤ Real.log (w (a := a) c d') - Real.log (w (a := a) c d) := by
  have h' := pos_of_pos H hd hd' c h
  have h1 := two_point_i H hd hd' c
  have e1 := lt_of_lt_of_le H.hξ (one_sub_pos H hd (a d' c) c)
  have e2 := lt_of_lt_of_le H.hξ (one_sub_pos H hd' (a d' c) c)
  unfold F at *
  set y := E.surv (a d' c) c
  have hle : w (a := a) c d * ((1 - d * y) / (1 - d' * y)) ≤ w (a := a) c d' := by
    rw [mul_div_assoc', div_le_iff₀ e2]; exact h1
  have := Real.log_le_log (by positivity) hle
  rw [Real.log_mul h.ne' (div_pos e1 e2).ne'] at this
  unfold psi
  linarith

lemma log_step_upper (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hd' : d' ∈ Ioo (0 : ℝ) 1) (c : E.C) (h : 0 < w (a := a) c d) :
    Real.log (w (a := a) c d') - Real.log (w (a := a) c d) ≤ psi d d' (F (a := a) c d) := by
  have h' := pos_of_pos H hd hd' c h
  have h2 := two_point_ii H hd hd' c
  have e1 := lt_of_lt_of_le H.hξ (one_sub_pos H hd (a d c) c)
  have e2 := lt_of_lt_of_le H.hξ (one_sub_pos H hd' (a d c) c)
  unfold F at *
  set y := E.surv (a d c) c
  have hle : w (a := a) c d' ≤ w (a := a) c d * ((1 - d * y) / (1 - d' * y)) := by
    rw [mul_div_assoc', le_div_iff₀ e2]; exact h2
  have := Real.log_le_log h' hle
  rw [Real.log_mul h.ne' (div_pos e1 e2).ne'] at this
  unfold psi
  linarith

/-- `D(δ) = log w_s(δ) - log w_t(δ)`. -/
noncomputable def D (s t : E.C) (δ : ℝ) : ℝ :=
  Real.log (w (a := a) s δ) - Real.log (w (a := a) t δ)

lemma D_step (H : Hyp E ξ a) {s t : E.C} (hFst : ∀ x ∈ Ioo (0 : ℝ) 1, F (a := a) t x ≤ F (a := a) s x)
    (hs0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) s x) (ht0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) t x)
    {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1) (hlt : d < d') :
    (d' - d) * (F (a := a) s d' - F (a := a) t d') -
        (d' - d) * (F (a := a) t d - F (a := a) t d') / ξ ^ 2 ≤
      D (a := a) s t d' - D (a := a) s t d := by
  have l1 := log_step_lower H hd hd' s (hs0 d hd)
  have l2 := log_step_upper H hd hd' t (ht0 d hd)
  have hanti := F_anti H hd hd' hlt t (ht0 d hd)
  obtain ⟨a1, a2⟩ := F_mem H s d'
  obtain ⟨b1, b2⟩ := F_mem H t d'
  obtain ⟨c1, c2⟩ := F_mem H t d
  have p1 := psi_sub_lower H.hξ hd.1 hlt hd'.2 b1 b2 a1 a2 (hFst d' hd')
  have p2 := psi_sub_upper H.hξ hd.1 hlt hd'.2 b1 b2 c1 c2 hanti
  unfold D
  linarith

lemma D_partition (H : Hyp E ξ a) {s t : E.C}
    (hFst : ∀ x ∈ Ioo (0 : ℝ) 1, F (a := a) t x ≤ F (a := a) s x)
    (hs0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) s x) (ht0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) t x)
    {δ₁ δ₂ : ℝ} (h₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (h₂ : δ₂ ∈ Ioo (0 : ℝ) 1) (hlt : δ₁ < δ₂) (m : ℝ)
    (hm : ∀ x ∈ Ioc δ₁ δ₂, m ≤ F (a := a) s x - F (a := a) t x) :
    (δ₂ - δ₁) * m ≤ D (a := a) s t δ₂ - D (a := a) s t δ₁ := by
  have hξ := H.hξ
  -- for every `N ≥ 1` the defect is at most `(δ₂ - δ₁)/(N ξ²)`
  have main : ∀ N : ℕ, 0 < N →
      (δ₂ - δ₁) * m - (δ₂ - δ₁) / N / ξ ^ 2 ≤ D (a := a) s t δ₂ - D (a := a) s t δ₁ := by
    intro N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    set h := (δ₂ - δ₁) / N with hh
    have hpos : 0 < h := div_pos (by linarith) hNr
    let x : ℕ → ℝ := fun j => δ₁ + j * h
    have hx0 : x 0 = δ₁ := by simp [x]
    have hxN : x N = δ₂ := by simp only [x, hh]; field_simp; ring
    have hxmem : ∀ j ≤ N, x j ∈ Ioo (0 : ℝ) 1 := by
      intro j hj
      have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
      have : x j ≤ δ₂ := by
        rw [← hxN]; simp only [x]; nlinarith
      exact ⟨by simp only [x]; nlinarith [h₁.1], lt_of_le_of_lt this h₂.2⟩
    have hxsucc : ∀ j, x (j + 1) - x j = h := by intro j; simp [x]; ring
    have hstep : ∀ j < N, h * m - h * (F (a := a) t (x j) - F (a := a) t (x (j + 1))) / ξ ^ 2 ≤
        D (a := a) s t (x (j + 1)) - D (a := a) s t (x j) := by
      intro j hj
      have hm' : m ≤ F (a := a) s (x (j + 1)) - F (a := a) t (x (j + 1)) := by
        apply hm
        have hj1 : ((j:ℝ) + 1) ≤ N := by exact_mod_cast hj
        refine ⟨?_, ?_⟩
        · simp only [x]; push_cast; nlinarith
        · rw [← hxN]; simp only [x]; push_cast; nlinarith
      have := D_step H hFst hs0 ht0 (hxmem j hj.le) (hxmem (j + 1) hj)
        (by have := hxsucc j; linarith)
      rw [hxsucc j] at this
      nlinarith
    have hind : ∀ k ≤ N, (k * h) * m - h * (F (a := a) t δ₁ - F (a := a) t (x k)) / ξ ^ 2 ≤
        D (a := a) s t (x k) - D (a := a) s t δ₁ := by
      intro k
      induction k with
      | zero => intro _; simp [hx0]
      | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hstep k hk
        push_cast
        have e : ((k:ℝ) + 1) * h * m - h * (F (a := a) t δ₁ - F (a := a) t (x (k + 1))) / ξ ^ 2 =
            ((k * h) * m - h * (F (a := a) t δ₁ - F (a := a) t (x k)) / ξ ^ 2) +
            (h * m - h * (F (a := a) t (x k) - F (a := a) t (x (k + 1))) / ξ ^ 2) := by ring
        rw [e]
        linarith
    have hfin := hind N le_rfl
    rw [hxN] at hfin
    have hF1 := F_mem H t δ₁
    have hF2 := F_mem H t δ₂
    have : (N : ℝ) * h * m = (δ₂ - δ₁) * m := by rw [hh]; field_simp
    have hb : h * (F (a := a) t δ₁ - F (a := a) t δ₂) / ξ ^ 2 ≤ h / ξ ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    rw [hh] at hb
    rw [hh] at this
    linarith
  -- let `N → ∞`
  by_contra hcon
  push Not at hcon
  set g := (δ₂ - δ₁) * m - (D (a := a) s t δ₂ - D (a := a) s t δ₁) with hg
  have hgpos : 0 < g := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((δ₂ - δ₁) / ξ ^ 2 / g)
  have hNpos : 0 < N := by
    have : (0:ℝ) < (δ₂ - δ₁) / ξ ^ 2 / g := by
      apply div_pos (div_pos (by linarith) (by positivity)) hgpos
    exact_mod_cast this.trans hN
  have := main N hNpos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have : g ≤ (δ₂ - δ₁) / N / ξ ^ 2 := by linarith
  rw [div_div, le_div_iff₀ (by positivity)] at this
  rw [div_div, div_lt_iff₀ (by positivity)] at hN
  nlinarith

lemma D_strict (H : Hyp E ξ a) {s t : E.C}
    (hFst : ∀ x ∈ Ioo (0 : ℝ) 1, F (a := a) t x < F (a := a) s x)
    (hs0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) s x) (ht0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) t x)
    {δ₁ δ₂ : ℝ} (h₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (h₂ : δ₂ ∈ Ioo (0 : ℝ) 1) (hlt : δ₁ < δ₂) :
    D (a := a) s t δ₁ < D (a := a) s t δ₂ := by
  have hFst' : ∀ x ∈ Ioo (0 : ℝ) 1, F (a := a) t x ≤ F (a := a) s x := fun x hx => (hFst x hx).le
  have antiT : AntitoneOn (F (a := a) t) (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    rcases hxy.lt_or_eq with h | h
    · exact F_anti H hx hy h t (ht0 x hx)
    · rw [h]
  have antiS : AntitoneOn (F (a := a) s) (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    rcases hxy.lt_or_eq with h | h
    · exact F_anti H hx hy h s (hs0 x hx)
    · rw [h]
  have hcount := antiT.countable_not_continuousWithinAt
  -- a continuity point `b ∈ (δ₁, δ₂)` of `F t`
  obtain ⟨b, hb, hbc⟩ : ∃ b ∈ Ioo δ₁ δ₂, ContinuousWithinAt (F (a := a) t) (Ioo (0 : ℝ) 1) b := by
    by_contra hcon
    push Not at hcon
    have hsub : Ioo δ₁ δ₂ ⊆ {x ∈ Ioo (0 : ℝ) 1 | ¬ContinuousWithinAt (F (a := a) t) (Ioo (0 : ℝ) 1) x} :=
      fun x hx => ⟨⟨h₁.1.trans hx.1, hx.2.trans h₂.2⟩, hcon x hx⟩
    have h0 := MeasureTheory.measure_mono_null hsub (hcount.measure_zero MeasureTheory.volume)
    rw [Real.volume_Ioo] at h0
    simp only [ENNReal.ofReal_eq_zero] at h0
    linarith
  have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨h₁.1.trans hb.1, hb.2.trans h₂.2⟩
  have hgap := hFst b hbI
  have hev : ∀ᶠ x in 𝓝[Ioo δ₁ b] b, F (a := a) t x < F (a := a) s b := by
    have h1 : ∀ᶠ x in 𝓝[Ioo (0 : ℝ) 1] b, F (a := a) t x < F (a := a) s b :=
      hbc.eventually (Iio_mem_nhds hgap)
    exact nhdsWithin_mono b (show Ioo δ₁ b ⊆ Ioo (0:ℝ) 1 from fun x hx => ⟨h₁.1.trans hx.1, hx.2.trans hbI.2⟩) h1
  have hmem : ∀ᶠ x in 𝓝[Ioo δ₁ b] b, x ∈ Ioo δ₁ b := self_mem_nhdsWithin
  have : (𝓝[Ioo δ₁ b] b).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hb.1]; infer_instance
  obtain ⟨a', ha'1, ha'2⟩ := (hev.and hmem).exists
  have ha'I : a' ∈ Ioo (0 : ℝ) 1 := ⟨h₁.1.trans ha'2.1, ha'2.2.trans hbI.2⟩
  have P1 := D_partition H hFst' hs0 ht0 h₁ ha'I ha'2.1 0 (fun x hx => by
    have := hFst' x ⟨h₁.1.trans hx.1, hx.2.trans_lt ha'I.2⟩; linarith)
  have P2 := D_partition H hFst' hs0 ht0 ha'I hbI ha'2.2 (F (a := a) s b - F (a := a) t a')
    (fun x hx => by
      have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨ha'I.1.trans hx.1, hx.2.trans_lt hbI.2⟩
      have e1 := antiS hxI hbI hx.2
      have e2 := antiT ha'I hxI hx.1.le
      linarith)
  have P3 := D_partition H hFst' hs0 ht0 hbI h₂ hb.2 0 (fun x hx => by
    have := hFst' x ⟨hbI.1.trans hx.1, hx.2.trans_lt h₂.2⟩; linarith)
  have : 0 < (b - a') * (F (a := a) s b - F (a := a) t a') :=
    mul_pos (by linarith [ha'2.2]) (by linarith)
  linarith

lemma pos_iff (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1)
    (c : E.C) : 0 < w (a := a) c d ↔ 0 < w (a := a) c d' :=
  ⟨pos_of_pos H hd hd' c, pos_of_pos H hd' hd c⟩

theorem env_patience (H : Hyp E ξ a)
    (hmono : ∀ δ ∈ Ioo (0 : ℝ) 1, StrictMono (fun c : E.C => E.surv (a δ c) c)) :
    ∀ δ₁ ∈ Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ →
      StrongSetLE (E.stackelbergSet δ₁) (E.stackelbergSet δ₂) := by
  intro δ₁ h₁ δ₂ h₂ hle
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  -- `hs : s ∈ argmax at δ₁`, `ht : t ∈ argmax at δ₂`
  rcases le_or_gt s t with hst | hts
  · have e1 : (s : ℝ) ⊓ t = s := inf_of_le_left (Subtype.coe_le_coe.mpr hst)
    have e2 : (s : ℝ) ⊔ t = t := sup_of_le_right (Subtype.coe_le_coe.mpr hst)
    rw [e1, e2]
    exact ⟨⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩
  · -- `t < s`: show `t` is optimal at `δ₁` and `s` at `δ₂`
    have e1 : (s : ℝ) ⊓ t = t := inf_of_le_right (Subtype.coe_le_coe.mpr hts.le)
    have e2 : (s : ℝ) ⊔ t = s := sup_of_le_left (Subtype.coe_le_coe.mpr hts.le)
    rw [e1, e2]
    rcases hle.lt_or_eq with hlt | heq
    swap
    · subst heq; exact ⟨⟨t, ht, rfl⟩, ⟨s, hs, rfl⟩⟩
    have hs' : ∀ d, w (a := a) d δ₁ ≤ w (a := a) s δ₁ := by
      intro d; have := hs d; rwa [lowerResp_eq H h₁, lowerResp_eq H h₁] at this
    have ht' : ∀ d, w (a := a) d δ₂ ≤ w (a := a) t δ₂ := by
      intro d; have := ht d; rwa [lowerResp_eq H h₂, lowerResp_eq H h₂] at this
    by_cases hz : w (a := a) t δ₁ = 0
    · -- everything vanishes
      have hz2 : w (a := a) t δ₂ = 0 := by
        by_contra hne
        have := (pos_iff H h₁ h₂ t).mpr (lt_of_le_of_ne (w_nonneg H h₂ t) (Ne.symm hne))
        rw [hz] at this; exact lt_irrefl _ this
      have hall2 : ∀ d, w (a := a) d δ₂ = 0 := fun d =>
        le_antisymm (hz2 ▸ ht' d) (w_nonneg H h₂ d)
      have hall1 : ∀ d, w (a := a) d δ₁ = 0 := by
        intro d
        by_contra hne
        have := (pos_iff H h₁ h₂ d).mp (lt_of_le_of_ne (w_nonneg H h₁ d) (Ne.symm hne))
        rw [hall2 d] at this; exact lt_irrefl _ this
      refine ⟨⟨t, fun d => ?_, rfl⟩, ⟨s, fun d => ?_, rfl⟩⟩
      · rw [lowerResp_eq H h₁, lowerResp_eq H h₁, hall1, hall1]
      · rw [lowerResp_eq H h₂, lowerResp_eq H h₂, hall2, hall2]
    · exfalso
      have ht1 : 0 < w (a := a) t δ₁ := lt_of_le_of_ne (w_nonneg H h₁ t) (Ne.symm hz)
      have hs1 : 0 < w (a := a) s δ₁ := lt_of_lt_of_le ht1 (hs' t)
      have ht0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) t x := fun x hx => (pos_iff H h₁ hx t).mp ht1
      have hs0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) s x := fun x hx => (pos_iff H h₁ hx s).mp hs1
      have hFst : ∀ x ∈ Ioo (0 : ℝ) 1, F (a := a) t x < F (a := a) s x :=
        fun x hx => hmono x hx hts
      have hD := D_strict H hFst hs0 ht0 h₁ h₂ hlt
      have hD1 : 0 ≤ D (a := a) s t δ₁ := by
        unfold D; have := Real.log_le_log ht1 (hs' t); linarith
      have hD2 : D (a := a) s t δ₂ ≤ 0 := by
        unfold D; have := Real.log_le_log (hs0 δ₂ h₂) (ht' s); linarith
      linarith

end Env

end ReputationExit.PatienceAux

open ReputationExit ReputationExit.PatienceAux MeasureTheory

theorem solution {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (h4 : G.toEnv.Assumption4) :
    ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ →
      StrongSetLE (G.toEnv.stackelbergSet δ₁) (G.toEnv.stackelbergSet δ₂) := by
  obtain ⟨a, ha⟩ := h4
  obtain ⟨hUV, _, ξ, hξ, _, hf⟩ := hG
  obtain ⟨_, _, _, _, _, hvnn, _, _⟩ := hUV
  have H : Hyp G.toEnv ξ a := by
    refine ⟨hξ, ?_, ?_, ?_, ?_, ?_⟩
    · intro r c
      exact integral_nonneg (fun x => (hf x c c.2).1.le)
    · intro r c
      haveI : ∀ i, Nonempty (A i) := fun i => nonempty_of_isProbabilityMeasure (r i : Measure (A i))
      have x0 : ∀ i, A i := fun i => Classical.choice inferInstance
      have hξ1 : 0 ≤ 1 - ξ := le_trans (hf x0 c c.2).1.le (hf x0 c c.2).2
      change ∫ x, G.f x c ∂(profileMeasure r) ≤ 1 - ξ
      haveI : IsProbabilityMeasure (profileMeasure r) := by unfold profileMeasure; infer_instance
      by_cases hint : Integrable (fun x => G.f x c) (profileMeasure r)
      · have := integral_mono hint (integrable_const (1 - ξ)) (fun x => (hf x c c.2).2)
        simpa [profileMeasure] using this
      · rw [integral_undef hint]; exact hξ1
    · intro r c
      exact integral_nonneg (fun x => mul_nonneg (hf x c c.2).1.le (hvnn x c c.2))
    · intro δ hδ c
      have h := ((ha δ hδ).1 c).symm ▸ (Set.mem_singleton (a δ c))
      exact h.1
    · intro δ hδ c r hr
      have h := ((ha δ hδ).1 c).symm ▸ (Set.mem_singleton (a δ c))
      exact h.2 r hr
  exact env_patience H (fun δ hδ => (ha δ hδ).2)
