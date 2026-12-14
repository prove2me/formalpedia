-- Prove2me | solution 1 for GeneralQPA.lemma_S4_18
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T13:03:03.610613+00:00
-- url     : https://prove2.me/submissions/49116f4a-6e60-47e3-b9eb-0ae0427a684b

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates
set_option autoImplicit false
namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

lemma q418_frac_lip {u u' w δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) (hu' : δ ≤ u') (hw : 0 ≤ w) :
    |u / (u + w) - u' / (u' + w)| ≤ |u - u'| / (2 * δ) := by
  have h1 : 0 < u + w := by linarith
  have h2 : 0 < u' + w := by linarith
  have e : u / (u + w) - u' / (u' + w) = w * (u - u') / ((u + w) * (u' + w)) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_nonneg hw, abs_of_pos (mul_pos h1 h2)]
  rw [div_le_div_iff₀ (mul_pos h1 h2) (by linarith)]
  have h3 : w * (2 * δ) ≤ (u + w) * (u' + w) := by nlinarith
  have := mul_le_mul_of_nonneg_left h3 (abs_nonneg (u - u'))
  nlinarith

lemma q418_gv_eq {D a R n : ℝ} (hDn : 0 < D * n) (ha : 0 ≤ a) (hR : 0 ≤ R) :
    D / (D + a * R / n) = (D * n) / (D * n + a * R) := by
  have hn : n ≠ 0 := by rintro rfl; simp at hDn
  have hpos : 0 < D * n + a * R := by nlinarith [mul_nonneg ha hR]
  have : D + a * R / n = (D * n + a * R) / n := by field_simp
  rw [this, div_div_eq_mul_div]

lemma q418_gv_le {D a R n : ℝ} (hDn : 0 < D * n) (ha : 0 ≤ a) (hR : 0 ≤ R) :
    0 < D / (D + a * R / n) ∧ D / (D + a * R / n) ≤ 1 := by
  rw [q418_gv_eq hDn ha hR]
  have hpos : 0 < D * n + a * R := by nlinarith [mul_nonneg ha hR]
  exact ⟨div_pos hDn hpos, (div_le_one hpos).2 (by nlinarith [mul_nonneg ha hR])⟩

lemma q418_gv_lip {D a R n n' e : ℝ} (he : 0 < e) (hDn : 0 < D * n) (hDn' : 0 < D * n')
    (hn : e ≤ |n|) (hn' : e ≤ |n'|) (ha : 0 ≤ a) (hR : 0 ≤ R) :
    |D / (D + a * R / n) - D / (D + a * R / n')| ≤ |n - n'| / (2 * e) := by
  rw [q418_gv_eq hDn ha hR, q418_gv_eq hDn' ha hR]
  have hD : D ≠ 0 := by rintro rfl; simp at hDn
  have hD' : 0 < |D| := abs_pos.2 hD
  have h1 : |D| * e ≤ D * n := by
    have : D * n = |D * n| := (abs_of_pos hDn).symm
    rw [this, abs_mul]; exact mul_le_mul_of_nonneg_left hn hD'.le
  have h2 : |D| * e ≤ D * n' := by
    have : D * n' = |D * n'| := (abs_of_pos hDn').symm
    rw [this, abs_mul]; exact mul_le_mul_of_nonneg_left hn' hD'.le
  have := q418_frac_lip (mul_pos hD' he) h1 h2 (mul_nonneg ha hR)
  refine this.trans (le_of_eq ?_)
  rw [← mul_sub, abs_mul]
  field_simp

/-- the factor for rows below the target, in terms of `n = x_k - x_i` -/
noncomputable def q418Fv (pk a R n : ℝ) : ℝ :=
  if n ≤ R then n * (pk - a) / (pk * R) else (pk - a) / ((pk - a) + a * R / n)

lemma q418_core_bd {pk a R n e : ℝ} (he : 0 < e) (ha : 0 ≤ a) (hpk : a < pk) (hR : 0 ≤ R)
    (hn : e ≤ n) : 0 ≤ q418Fv pk a R n ∧ q418Fv pk a R n ≤ 1 := by
  unfold q418Fv
  split_ifs with h
  · have hR' : 0 < R := by linarith
    have hp : 0 < pk := by linarith
    have hD : 0 < pk - a := by linarith
    refine ⟨div_nonneg (mul_nonneg (by linarith) hD.le) (mul_pos hp hR').le, (div_le_one (mul_pos hp hR')).2 ?_⟩
    nlinarith
  · have hD : 0 < pk - a := by linarith
    have := q418_gv_le (D := pk - a) (a := a) (R := R) (n := n) (mul_pos hD (by linarith)) ha hR
    exact ⟨this.1.le, this.2⟩

lemma q418_core_aux {pk a R n n' e : ℝ} (he : 0 < e) (ha : 0 ≤ a) (hpk : a < pk) (hR : 0 ≤ R)
    (hn : e ≤ n) (hn' : e ≤ n') (h1 : n ≤ R) (h2 : R < n') :
    |q418Fv pk a R n - q418Fv pk a R n'| ≤ |n - n'| / e := by
  have hD : 0 < pk - a := by linarith
  have hp : 0 < pk := by linarith
  have hR' : 0 < R := by linarith
  have hq1 : q418Fv pk a R n = n * (pk - a) / (pk * R) := by
    unfold q418Fv; rw [if_pos h1]
  have hq2 : q418Fv pk a R n' = (pk - a) / ((pk - a) + a * R / n') := by
    unfold q418Fv; rw [if_neg (not_le.2 h2)]
  have hmid : (pk - a) / ((pk - a) + a * R / R) = (pk - a) / pk := by
    rw [mul_div_cancel_right₀ _ hR'.ne']; congr 1; ring
  have hlip := q418_gv_lip (D := pk - a) (a := a) (R := R) (n := R) (n' := n') he
    (mul_pos hD (by linarith)) (mul_pos hD (by linarith)) (by rw [abs_of_pos hR']; linarith)
    (by rw [abs_of_pos (by linarith)]; exact hn') ha hR
  rw [hmid] at hlip
  have hA : |n * (pk - a) / (pk * R) - (pk - a) / pk| ≤ |n - R| / e := by
    have : n * (pk - a) / (pk * R) - (pk - a) / pk = ((pk - a) / (pk * R)) * (n - R) := by
      field_simp
    rw [this, abs_mul, abs_of_pos (div_pos hD (mul_pos hp hR'))]
    have : (pk - a) / (pk * R) ≤ 1 / e := by
      rw [div_le_div_iff₀ (mul_pos hp hR') he]
      nlinarith
    calc (pk - a) / (pk * R) * |n - R| ≤ 1 / e * |n - R| :=
          mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = |n - R| / e := by ring
  rw [hq1, hq2]
  calc |n * (pk - a) / (pk * R) - (pk - a) / ((pk - a) + a * R / n')|
      ≤ |n * (pk - a) / (pk * R) - (pk - a) / pk| + |(pk - a) / pk - (pk - a) / ((pk - a) + a * R / n')| := abs_sub_le _ _ _
    _ ≤ |n - R| / e + |R - n'| / (2 * e) := add_le_add hA hlip
    _ ≤ |n - n'| / e := by
      rw [abs_of_nonpos (by linarith : n - R ≤ 0), abs_of_nonpos (by linarith : R - n' ≤ 0),
        abs_of_nonpos (by linarith : n - n' ≤ 0)]
      have : (-(R - n')) / (2 * e) ≤ (-(R - n')) / e := by
        apply div_le_div_of_nonneg_left (by linarith) he (by linarith)
      have e2 : (-(n - R)) / e + (-(R - n')) / e = (-(n - n')) / e := by ring
      linarith

lemma q418_core_lip {pk a R n n' e : ℝ} (he : 0 < e) (ha : 0 ≤ a) (hpk : a < pk) (hR : 0 ≤ R)
    (hn : e ≤ n) (hn' : e ≤ n') :
    |q418Fv pk a R n - q418Fv pk a R n'| ≤ |n - n'| / e := by
  have hD : 0 < pk - a := by linarith
  have hp : 0 < pk := by linarith
  by_cases h1 : n ≤ R <;> by_cases h2 : n' ≤ R
  · have hR' : 0 < R := by linarith
    have hq1 : q418Fv pk a R n = n * (pk - a) / (pk * R) := by unfold q418Fv; rw [if_pos h1]
    have hq2 : q418Fv pk a R n' = n' * (pk - a) / (pk * R) := by unfold q418Fv; rw [if_pos h2]
    rw [hq1, hq2]
    have : n * (pk - a) / (pk * R) - n' * (pk - a) / (pk * R) = ((pk - a) / (pk * R)) * (n - n') := by
      field_simp
    rw [this, abs_mul, abs_of_pos (div_pos hD (mul_pos hp hR'))]
    have : (pk - a) / (pk * R) ≤ 1 / e := by
      rw [div_le_div_iff₀ (mul_pos hp hR') he]
      nlinarith
    calc (pk - a) / (pk * R) * |n - n'| ≤ 1 / e * |n - n'| :=
          mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = |n - n'| / e := by ring
  · have := q418_core_aux he ha hpk hR hn hn' h1 (not_le.1 h2)
    exact this
  · have := q418_core_aux he ha hpk hR hn' hn h2 (not_le.1 h1)
    rw [abs_sub_comm, abs_sub_comm n]; exact this
  · have hq1 : q418Fv pk a R n = (pk - a) / ((pk - a) + a * R / n) := by unfold q418Fv; rw [if_neg h1]
    have hq2 : q418Fv pk a R n' = (pk - a) / ((pk - a) + a * R / n') := by unfold q418Fv; rw [if_neg h2]
    rw [hq1, hq2]
    have := q418_gv_lip (D := pk - a) (a := a) (R := R) (n := n) (n' := n') he
      (mul_pos hD (by linarith)) (mul_pos hD (by linarith)) (by rw [abs_of_pos (by linarith)]; exact hn)
      (by rw [abs_of_pos (by linarith)]; exact hn') ha hR
    refine this.trans ?_
    apply div_le_div_of_nonneg_left (abs_nonneg _) he (by linarith)

lemma q418_prod_sub {ι : Type*} (s : Finset ι) (f g c : ι → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (hg : ∀ i, |g i| ≤ 1) (h : ∀ i, |f i - g i| ≤ c i) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, c i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hQ : |∏ i ∈ s, g i| ≤ 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hg i)
    have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i
        = f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |f a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, c i :=
      (mul_le_mul (hf a) ih (abs_nonneg _) zero_le_one).trans (by simpa using le_rfl)
    have h2 : |f a - g a| * |∏ i ∈ s, g i| ≤ c a := by
      calc _ ≤ |f a - g a| * 1 := mul_le_mul_of_nonneg_left hQ (abs_nonneg _)
        _ ≤ c a := by simpa using h a
    linarith

lemma q418_term_ge {d : ℕ} (x : Fin d → ℝ) (hx : Antitone x) (k : Fin d) {R : ℝ} (hR : 0 ≤ R) :
    k ≤ realTerminal x k R := by
  unfold realTerminal
  split_ifs with h
  · have hmem := Finset.min'_mem _ h
    rw [Finset.mem_filter] at hmem
    by_contra hlt
    push Not at hlt
    have hk : (Finset.min' _ h).val + 1 < d := by
      have : (Finset.min' _ h).val < k.val := hlt
      omega
    have := hmem.2 hk
    have hle : x k ≤ x (nextRow _ hk) := hx (by
      show (Finset.min' _ h).val + 1 ≤ k.val
      have : (Finset.min' _ h).val < k.val := hlt
      omega)
    linarith
  · exact le_rfl

lemma q418_term_iff {d : ℕ} (x : Fin d → ℝ) (hx : Antitone x) (k : Fin d) (R : ℝ) (i : Fin d)
    (hi : k < i) : i ≤ realTerminal x k R ↔ x k - x i ≤ R := by
  have hne : (Finset.univ.filter fun i : Fin d =>
      ∀ h : i.val + 1 < d, R < x k - x (nextRow i h)).Nonempty := by
    refine ⟨⟨d - 1, by have := k.2; omega⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exfalso; have := k.2; have h' : d - 1 + 1 < d := h; omega
  unfold realTerminal
  rw [dif_pos hne]
  have hmem := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at hmem
  constructor
  · intro hle
    have hi1 : 1 ≤ i.val := by have : k.val < i.val := hi; omega
    let j : Fin d := ⟨i.val - 1, by have := i.2; omega⟩
    have hjt : j < Finset.min' _ hne := by
      show i.val - 1 < (Finset.min' _ hne).val
      have : i.val ≤ (Finset.min' _ hne).val := hle
      omega
    have hjn : ¬ (j ∈ Finset.univ.filter fun i : Fin d =>
      ∀ h : i.val + 1 < d, R < x k - x (nextRow i h)) := by
      intro hj
      exact absurd (Finset.min'_le _ _ hj) (not_le.2 hjt)
    rw [Finset.mem_filter] at hjn
    push Not at hjn
    obtain ⟨h, hh⟩ := hjn (Finset.mem_univ _)
    have : nextRow j h = i := by
      apply Fin.ext; show i.val - 1 + 1 = i.val; omega
    rw [this] at hh
    linarith
  · intro hR
    by_contra hlt
    push Not at hlt
    have hk : (Finset.min' _ hne).val + 1 < d := by
      have : (Finset.min' _ hne).val < i.val := hlt
      have := i.2; omega
    have h1 := hmem.2 hk
    have hle : x i ≤ x (nextRow _ hk) := hx (by
      show (Finset.min' _ hne).val + 1 ≤ i.val
      have : (Finset.min' _ hne).val < i.val := hlt
      omega)
    linarith

/-- factor of row `i` -/
noncomputable def q418F {d : ℕ} (p : Fin d → ℝ) (k : Fin d) (R : ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  if i = k then 1 else
    if k < i ∧ x k - x i ≤ R then nGap x k i * specGap p k i / (p k * R)
    else specGap p k i / (specGap p k i + p i * R / nGap x k i)

lemma q418_main_eq {d : ℕ} (p : Fin d → ℝ) (k : Fin d) {R : ℝ} (hR : 0 ≤ R) (x : Fin d → ℝ)
    (hx : Antitone x) : mainTermAll p k R x = ∏ i, q418F p k R x i := by
  unfold mainTermAll
  rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hge := q418_term_ge x hx k hR
  rcases lt_trichotomy i k with h | h | h
  · have h1 : ¬ k < i := not_lt.2 h.le
    have h2 : ¬ k ≤ i := not_le.2 h
    simp [q418F, h.ne, h1, h2]
  · subst h
    simp [q418F, hge]
  · have := q418_term_iff x hx k R i h
    have hik : i ≠ k := h.ne'
    have h2 : k ≤ i := h.le
    by_cases hc : x k - x i ≤ R
    · have : i ≤ realTerminal x k R := this.2 hc
      simp [q418F, hik, h, hc, this, h2]
    · have : ¬ i ≤ realTerminal x k R := fun h' => hc (this.1 h')
      simp [q418F, hik, h, hc, this, h2]

lemma q418_coord {d : ℕ} (x y : Fin d → ℝ) (j : Fin d) : |x j - y j| ≤ l2dist x y := by
  unfold l2dist
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun i => (x i - y i) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)

lemma q418_F_lt {d : ℕ} (p : Fin d → ℝ) (k : Fin d) (R : ℝ) (x : Fin d → ℝ) (i : Fin d)
    (h : i < k) : q418F p k R x i =
      (p k - p i) / ((p k - p i) + p i * R / (x k - x i)) := by
  have h1 : ¬ k < i := not_lt.2 h.le
  simp [q418F, h.ne, h1, nGap, specGap]

lemma q418_F_gt {d : ℕ} (p : Fin d → ℝ) (k : Fin d) (R : ℝ) (x : Fin d → ℝ) (i : Fin d)
    (h : k < i) : q418F p k R x i = q418Fv (p k) (p i) R (x k - x i) := by
  have hik : i ≠ k := h.ne'
  by_cases hc : x k - x i ≤ R <;> simp [q418F, q418Fv, hik, h, hc, nGap, specGap]

lemma q418_F_all {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) (e : ℝ)
    (he : 0 < e) (hg : ∀ i j : Fin d, i < j → e < p i - p j) {R : ℝ} (hR : 0 ≤ R)
    (x y : Fin d → ℝ) (hx : x ∈ typicalRegion p e) (hy : y ∈ typicalRegion p e) (i : Fin d) :
    |q418F p k R x i| ≤ 1 ∧ |q418F p k R x i - q418F p k R y i| ≤
      (|x k - y k| + |x i - y i|) / e := by
  obtain ⟨⟨_, hp0, _⟩, hps⟩ := hp
  obtain ⟨_, _, _, hxg, _⟩ := hx
  obtain ⟨_, _, _, hyg, _⟩ := hy
  have hnn : |(x k - x i) - (y k - y i)| ≤ |x k - y k| + |x i - y i| := by
    have : (x k - x i) - (y k - y i) = (x k - y k) - (x i - y i) := by ring
    rw [this]; exact abs_sub _ _
  rcases lt_trichotomy i k with h | h | h
  · rw [q418_F_lt p k R x i h, q418_F_lt p k R y i h]
    have hD : p k - p i < 0 := by linarith [hps h]
    have hn : x k - x i ≤ -e := by linarith [hxg i k h]
    have hn' : y k - y i ≤ -e := by linarith [hyg i k h]
    have hDn : 0 < (p k - p i) * (x k - x i) := mul_pos_of_neg_of_neg hD (by linarith)
    have hDn' : 0 < (p k - p i) * (y k - y i) := mul_pos_of_neg_of_neg hD (by linarith)
    have hb := q418_gv_le (a := p i) (R := R) hDn (hp0 i) hR
    have hl := q418_gv_lip (a := p i) (R := R) he hDn hDn'
      (by rw [abs_of_nonpos (by linarith)]; linarith)
      (by rw [abs_of_nonpos (by linarith)]; linarith) (hp0 i) hR
    refine ⟨by rw [abs_of_pos hb.1]; exact hb.2, hl.trans ?_⟩
    calc |(x k - x i) - (y k - y i)| / (2 * e) ≤ |(x k - x i) - (y k - y i)| / e :=
          div_le_div_of_nonneg_left (abs_nonneg _) he (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right hnn he.le
  · subst h
    simp [q418F]
    positivity
  · rw [q418_F_gt p k R x i h, q418_F_gt p k R y i h]
    have hn : e ≤ x k - x i := (hxg k i h)
    have hn' : e ≤ y k - y i := (hyg k i h)
    have hlt : p i < p k := hps h
    have hb := q418_core_bd he (hp0 i) hlt hR hn
    refine ⟨by rw [abs_of_nonneg hb.1]; exact hb.2, ?_⟩
    exact (q418_core_lip he (hp0 i) hlt hR hn hn').trans
      (div_le_div_of_nonneg_right hnn he.le)

theorem main {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : IsAdmissibleEps p ϵ) :
    ∃ L : ℝ, ∀ R : ℝ, 0 ≤ R → ∀ x ∈ typicalRegion p ϵ, ∀ y ∈ typicalRegion p ϵ,
      |mainTermAll p k R x - mainTermAll p k R y| ≤ L * l2dist x y := by
  obtain ⟨he, hg⟩ := hϵ
  refine ⟨2 * d / ϵ, fun R hR x hx y hy => ?_⟩
  rw [q418_main_eq p k hR x hx.1, q418_main_eq p k hR y hy.1]
  have hall := fun i => q418_F_all p hp k ϵ he hg hR x y hx hy i
  have hall' := fun i => q418_F_all p hp k ϵ he hg hR y x hy hx i
  refine (q418_prod_sub Finset.univ _ _ (fun i => (|x k - y k| + |x i - y i|) / ϵ)
    (fun i => (hall i).1) (fun i => (hall' i).1) (fun i => (hall i).2)).trans ?_
  have hc : ∀ i : Fin d, (|x k - y k| + |x i - y i|) / ϵ ≤ 2 * l2dist x y / ϵ := fun i =>
    div_le_div_of_nonneg_right (by linarith [q418_coord x y k, q418_coord x y i]) he.le
  calc ∑ i : Fin d, (|x k - y k| + |x i - y i|) / ϵ ≤ ∑ _i : Fin d, 2 * l2dist x y / ϵ :=
        Finset.sum_le_sum fun i _ => hc i
    _ = 2 * d / ϵ * l2dist x y := by simp; ring

end GeneralQPA

theorem solution {d : ℕ} (p : Fin d → ℝ) (hp : GeneralQPA.IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : GeneralQPA.IsAdmissibleEps p ϵ) :
    ∃ L : ℝ, ∀ R : ℝ, 0 ≤ R → ∀ x ∈ GeneralQPA.typicalRegion p ϵ, ∀ y ∈ GeneralQPA.typicalRegion p ϵ,
      |GeneralQPA.mainTermAll p k R x - GeneralQPA.mainTermAll p k R y| ≤ L * GeneralQPA.l2dist x y :=
  GeneralQPA.main p hp k ϵ hϵ
