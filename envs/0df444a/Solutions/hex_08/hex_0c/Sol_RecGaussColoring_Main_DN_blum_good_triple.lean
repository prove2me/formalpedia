-- Prove2me | solution 1 for RecGaussColoring.Main.DN.blum_good_triple
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:06:13.927688+00:00
-- url     : https://prove2.me/submissions/514fefca-de1e-4c7d-a9b4-5372d9b9d111

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN4

open RecGaussColoring.Main RecGaussColoring.Main.DN

/-! ## Blum's Lemma 10 (balls in boxes) -/

lemma boxes {ι : Type*} (B : Finset ι) (red tot : ι → ℝ) (ε k : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hred : ∀ i ∈ B, 0 ≤ red i) (hle : ∀ i ∈ B, red i ≤ tot i)
    (hr : 0 < ∑ i ∈ B, red i) (hk : (B.card : ℝ) ≤ k) :
    ∃ i ∈ B, ε * (∑ j ∈ B, red j) / k ≤ red i ∧
      (1 - ε) * (∑ j ∈ B, red j) * tot i ≤ (∑ j ∈ B, tot j) * red i := by
  set r := ∑ j ∈ B, red j with hrdef
  set b := ∑ j ∈ B, tot j with hbdef
  have hBne : B.Nonempty := by
    rcases B.eq_empty_or_nonempty with h | h
    · rw [hrdef, h, Finset.sum_empty] at hr; exact absurd hr (lt_irrefl 0)
    · exact h
  have hk0 : 0 < k := lt_of_lt_of_le (by exact_mod_cast hBne.card_pos) hk
  set G := B.filter (fun i => ε * r / k ≤ red i) with hG
  have h1 : ∑ i ∈ B.filter (fun i => ¬ (ε * r / k ≤ red i)), red i ≤ ε * r := by
    have := Finset.sum_le_card_nsmul (B.filter (fun i => ¬ (ε * r / k ≤ red i))) red (ε * r / k)
      (fun i hi => le_of_lt (not_le.mp (Finset.mem_filter.mp hi).2))
    rw [nsmul_eq_mul] at this
    have hc : ((B.filter (fun i => ¬ (ε * r / k ≤ red i))).card : ℝ) ≤ k :=
      le_trans (by exact_mod_cast Finset.card_filter_le _ _) hk
    have hq : 0 ≤ ε * r / k := div_nonneg (mul_nonneg hε0 hr.le) hk0.le
    calc _ ≤ _ := this
      _ ≤ k * (ε * r / k) := mul_le_mul_of_nonneg_right hc hq
      _ = ε * r := by field_simp
  have h2 := Finset.sum_filter_add_sum_filter_not B (fun i => ε * r / k ≤ red i) red
  rw [← hrdef] at h2
  have hGsum : (1 - ε) * r ≤ ∑ i ∈ G, red i := by rw [hG]; linarith
  have hGne : G.Nonempty := by
    rcases G.eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty] at hGsum
      have : 0 < (1 - ε) * r := mul_pos (by linarith) hr
      linarith
    · exact h
  have hsub : G ⊆ B := Finset.filter_subset _ _
  have h3 : ∑ i ∈ G, tot i ≤ b :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => le_trans (hred i hi) (hle i hi))
  have hb0 : 0 ≤ b := Finset.sum_nonneg (fun i hi => le_trans (hred i hi) (hle i hi))
  have key : ∑ i ∈ G, (1 - ε) * r * tot i ≤ ∑ i ∈ G, b * red i := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hc0 : 0 ≤ (1 - ε) * r := mul_nonneg (by linarith) hr.le
    calc (1 - ε) * r * ∑ i ∈ G, tot i ≤ (1 - ε) * r * b := mul_le_mul_of_nonneg_left h3 hc0
      _ = b * ((1 - ε) * r) := by ring
      _ ≤ b * ∑ i ∈ G, red i := mul_le_mul_of_nonneg_left hGsum hb0
  obtain ⟨i, hiG, hi⟩ := Finset.exists_le_of_sum_le hGne key
  exact ⟨i, hsub hiG, (Finset.mem_filter.mp hiG).2, hi⟩

/-! ## Degree bins -/

lemma binLo_succ (m i : ℕ) : binLo m (i + 1) = binLo m i * (1 + 1 / (m : ℚ)) := by
  simp [binLo, pow_succ]

lemma binLo_pos (m i : ℕ) : 0 < binLo m i := by
  unfold binLo; positivity

lemma binLo_mono {m : ℕ} (hm : 1 ≤ m) {i j : ℕ} (h : i ≤ j) : binLo m i ≤ binLo m j := by
  unfold binLo
  apply pow_le_pow_right₀ _ h
  have : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
  linarith

lemma exists_bin_above (m d : ℕ) (hm : 1 ≤ m) : ∃ i, (d : ℚ) < binLo m (i + 1) := by
  refine ⟨m * d, ?_⟩
  unfold binLo
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have h := one_add_mul_le_pow (a := (1 / (m : ℚ))) (by
    have : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
    linarith) (m * d + 1)
  have : ((m * d + 1 : ℕ) : ℚ) * (1 / (m : ℚ)) = d + 1 / m := by
    push_cast; field_simp
  rw [this] at h
  have : (0 : ℚ) < 1 / (m : ℚ) := by positivity
  linarith

/-- The bin index of a degree `d ≥ 1`. -/
def bidx (m d : ℕ) : ℕ :=
  if h : ∃ i, (d : ℚ) < binLo m (i + 1) then Nat.find h else 0

lemma inBin_bidx {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) : inBin m (bidx m d) d := by
  have h := exists_bin_above m d hm
  unfold bidx
  rw [dif_pos h]
  refine ⟨?_, Nat.find_spec h⟩
  rcases hk : Nat.find h with _ | k
  · simp [binLo]; exact_mod_cast hd
  · have := Nat.find_min h (show k < Nat.find h by omega)
    exact not_lt.mp this

lemma inBin_unique {m d i j : ℕ} (hm : 1 ≤ m) (hi : inBin m i d) (hj : inBin m j d) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := binLo_mono hm (show i + 1 ≤ j by omega)
    have := hi.2; have := hj.1; linarith
  · exact h
  · have := binLo_mono hm (show j + 1 ≤ i by omega)
    have := hj.2; have := hi.1; linarith

lemma inBin_iff {m d i : ℕ} (hm : 1 ≤ m) : inBin m i d ↔ 1 ≤ d ∧ bidx m d = i := by
  constructor
  · intro h
    have hd : 1 ≤ d := by
      have h1 := h.1
      have : (1 : ℚ) ≤ binLo m i := by
        have := binLo_mono hm (Nat.zero_le i); simpa [binLo] using this
      have : (1 : ℚ) ≤ d := le_trans this h1
      exact_mod_cast this
    exact ⟨hd, inBin_unique hm (inBin_bidx hm hd) h⟩
  · rintro ⟨hd, rfl⟩; exact inBin_bidx hm hd

lemma bidx_le_mul {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) : bidx m d ≤ m * d := by
  have h := (inBin_bidx hm hd).1
  unfold binLo at h
  have h2 := one_add_mul_le_pow (a := (1 / (m : ℚ))) (by
    have : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
    linarith) (bidx m d)
  have h3 : ((bidx m d : ℕ) : ℚ) * (1 / (m : ℚ)) ≤ d - 1 := by linarith
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h4 : ((bidx m d : ℕ) : ℚ) ≤ m * d := by
    have : ((bidx m d : ℕ) : ℚ) ≤ m * (d - 1) := by
      rw [mul_one_div] at h3
      rwa [div_le_iff₀ hm', mul_comm] at h3
    nlinarith
  exact_mod_cast h4

lemma bidx_le_log {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (bidx m d : ℝ) ≤ ((m : ℝ) + 1) * Real.log d := by
  have h := (inBin_bidx hm hd).1
  unfold binLo at h
  have hR : ((1 + 1 / (m : ℝ)) ^ (bidx m d)) ≤ (d : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at this; exact this
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < 1 + 1 / (m : ℝ) := by positivity
  have hl := Real.log_le_log (by positivity) hR
  rw [Real.log_pow] at hl
  have hlog : 1 / ((m : ℝ) + 1) ≤ Real.log (1 + 1 / (m : ℝ)) := by
    have := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 + 1 / (m : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by field_simp; ring
    linarith
  have hb : (0 : ℝ) ≤ bidx m d := by positivity
  have : (bidx m d : ℝ) * (1 / ((m : ℝ) + 1)) ≤ Real.log d :=
    le_trans (mul_le_mul_of_nonneg_left hlog hb) hl
  rw [mul_one_div, div_le_iff₀ (by positivity)] at this
  linarith

/-- The number of nonempty bins among degrees in `[1, n]` is at most `(m+3) log(n+2)`. -/
lemma card_image_bidx {α : Type*} (X : Finset α) (F : α → ℕ) {m n : ℕ} (hm : 1 ≤ m)
    (hF : ∀ w ∈ X, 1 ≤ F w ∧ F w ≤ n) :
    ((X.image (fun w => bidx m (F w))).card : ℝ) ≤ ((m : ℝ) + 3) * Real.log ((n : ℝ) + 2) := by
  rcases X.eq_empty_or_nonempty with hX | hX
  · subst hX; simp only [Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
    positivity
  obtain ⟨w0, hw0⟩ := hX
  have hn : 1 ≤ n := le_trans (hF w0 hw0).1 (hF w0 hw0).2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set K := ⌊((m : ℝ) + 1) * Real.log n⌋₊ + 1
  have hsub : X.image (fun w => bidx m (F w)) ⊆ Finset.range K := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    refine le_trans (bidx_le_log hm (hF w hw).1) ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log (by exact_mod_cast (hF w hw).1) (by exact_mod_cast (hF w hw).2)
  have hc : ((X.image (fun w => bidx m (F w))).card : ℝ) ≤ K := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range K).le
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hK : (K : ℝ) ≤ ((m : ℝ) + 1) * Real.log n + 1 := by
    simp only [K]; push_cast
    linarith [Nat.floor_le (show 0 ≤ ((m : ℝ) + 1) * Real.log n by positivity)]
  have hl1 : Real.log n ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  have hl2 : (1 : ℝ) / 2 ≤ Real.log ((n : ℝ) + 2) := by
    have : Real.log 2 ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
    have := Real.log_two_gt_d9
    linarith
  have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hl1 hm0]



lemma inBin_real {m i d : ℕ} (h : inBin m i d) :
    ((binLo m i : ℚ) : ℝ) ≤ d ∧ (d : ℝ) < ((binLo m i : ℚ) : ℝ) * (1 + 1 / (m : ℝ)) := by
  obtain ⟨h1, h2⟩ := h
  rw [binLo_succ] at h2
  constructor
  · have := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at this ⊢; exact this
  · have := (Rat.cast_lt (K := ℝ)).mpr h2; push_cast at this ⊢; exact this

lemma arith1 (m L Δ : ℝ) (hm : 20 ≤ m) (hL : 1 / 2 ≤ L) (hΔ : 0 ≤ Δ) :
    1 / (8 * m ^ 2 * (m + 3)) * Δ / L ^ 2 ≤ (1 / m) ^ 2 * Δ / ((m + 3) * L) := by
  have hm0 : 0 < m := by linarith
  have hL0 : 0 < L := by linarith
  have key : 1 / (8 * m ^ 2 * (m + 3)) * Δ / L ^ 2 =
      ((1 / m) ^ 2 * Δ / ((m + 3) * L)) * (1 / (8 * L)) := by
    field_simp
  rw [key]
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_one (by positivity)]; linarith

lemma arith2 (m L Δ s : ℝ) (hm : 20 ≤ m) (hL : 1 / 2 ≤ L) (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) :
    1 / (8 * m ^ 2 * (m + 3)) * s * Δ / L ^ 2 ≤
      (1 / m) * ((1 - 3 * (1 / m)) / 2) * (Δ * s) / ((m + 3) * L) := by
  have hm0 : 0 < m := by linarith
  have hL0 : 0 < L := by linarith
  have k1 : 1 / (8 * m ^ 2 * (m + 3)) * s * Δ / L ^ 2 =
      ((Δ * s) / (m * (m + 3) * L)) * (1 / (8 * m * L)) := by field_simp
  have k2 : (1 / m) * ((1 - 3 * (1 / m)) / 2) * (Δ * s) / ((m + 3) * L) =
      ((Δ * s) / (m * (m + 3) * L)) * ((m - 3) / (2 * m)) := by field_simp
  rw [k1, k2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ 8 * m * (m - 3) by nlinarith)]

/-! ## Graph facts -/

section graph
variable (I : Graph3)

lemma deg_le_n (Y : Finset (Fin I.n)) (v : Fin I.n) : deg I Y v ≤ I.n := by
  unfold deg nbIn
  exact (Finset.card_filter_le _ _).trans ((Finset.card_le_univ _).trans (by simp))

lemma deg_mono {Y Z : Finset (Fin I.n)} (h : Y ⊆ Z) (v : Fin I.n) : deg I Y v ≤ deg I Z v := by
  unfold deg nbIn
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma minDeg_le_deg (w : Fin I.n) : minDeg I ≤ deg I Finset.univ w := by
  unfold minDeg deg nbIn
  have h := I.G.minDegree_le_degree w
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  convert h using 2
  ext x; simp

lemma swap_sum (A B : Finset (Fin I.n)) (h : Fin I.n → ℝ) :
    ∑ v ∈ A, ∑ w ∈ nbIn I B v, h w = ∑ w ∈ B, h w * (deg I A w : ℝ) := by
  simp only [nbIn, deg, Finset.sum_filter, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hvw : I.G.Adj v w
  · simp [hvw, hvw.symm]
  · have : ¬ I.G.Adj w v := fun h => hvw h.symm
    simp [hvw, this]

lemma swap_deg (A B : Finset (Fin I.n)) :
    ∑ v ∈ A, (deg I B v : ℝ) = ∑ w ∈ B, (deg I A w : ℝ) := by
  have := swap_sum I A B (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at this
  simpa [deg] using this

end graph

theorem core (m : ℕ) (hm : 20 ≤ m) (P : Prm) (I : Graph3) (hP : P.binM = m)
    (h3 : ThreeColorable I) (hΔ : 0 < minDeg I) :
    ∃ x ∈ tripleList I P,
      1 / (8 * (m : ℝ) ^ 2 * ((m : ℝ) + 3)) * (minDeg I : ℝ) / Real.log ((I.n : ℝ) + 2) ^ 2 ≤
        ((tripleSets I P x.1 x.2.1 x.2.2).1.card : ℝ) ∧
      1 / (8 * (m : ℝ) ^ 2 * ((m : ℝ) + 3)) * ((tripleSets I P x.1 x.2.1 x.2.2).1.card : ℝ) *
          (minDeg I : ℝ) / Real.log ((I.n : ℝ) + 2) ^ 2 ≤
        (edgeCount I (tripleSets I P x.1 x.2.1 x.2.2).1 (tripleSets I P x.1 x.2.1 x.2.2).2 : ℝ) ∧
      ∃ R ⊆ (tripleSets I P x.1 x.2.1 x.2.2).2, Independent I R ∧
        (1 / 2 : ℝ) * (1 - 5 / (m : ℝ)) * ((tripleSets I P x.1 x.2.1 x.2.2).2.card : ℝ) ≤
          (R.card : ℝ) := by
  obtain ⟨C⟩ := h3
  have hm1 : 1 ≤ m := by omega
  have hmR : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hn : 1 ≤ I.n := by
    by_contra h0
    have : I.n = 0 := by omega
    have hsub : Subsingleton (Fin I.n) := by rw [this]; infer_instance
    have : minDeg I = 0 := by unfold minDeg; simp
    omega
  set δ : ℝ := 1 / (m : ℝ) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδs : δ ≤ 1 / 20 := by rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) hmR
  set L : ℝ := Real.log ((I.n : ℝ) + 2) with hL
  have hL2 : (1 : ℝ) / 2 ≤ L := by
    have : Real.log 2 ≤ L :=
      Real.log_le_log (by norm_num) (by linarith [(I.n).cast_nonneg (α := ℝ)])
    linarith [Real.log_two_gt_d9]
  set k : ℝ := ((m : ℝ) + 3) * L with hk
  have hk0 : 0 < k := by rw [hk]; have : (0:ℝ) < L := by linarith
                         positivity
  set Δ : ℝ := (minDeg I : ℝ) with hΔdef
  have hΔ1 : (1 : ℝ) ≤ Δ := by rw [hΔdef]; exact_mod_cast hΔ
  set d : Fin I.n → ℝ := fun w => (deg I Finset.univ w : ℝ) with hd
  have hdΔ : ∀ w, Δ ≤ d w := fun w => by
    simp only [hd, hΔdef]; exact_mod_cast minDeg_le_deg I w
  have hdeg1 : ∀ w, 1 ≤ deg I Finset.univ w := fun w => le_trans hΔ (minDeg_le_deg I w)
  -- red colour class: the one with the largest degree sum
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ
    (fun a : Fin 3 => ∑ x ∈ Finset.univ.filter (fun x => C x = a), d x) Finset.univ_nonempty
  set R := Finset.univ.filter (fun x => C x = a) with hR
  set NR := Finset.univ.filter (fun x => ¬ C x = a) with hNR
  have hnbR : ∀ v ∈ R, ∀ w, I.G.Adj v w → w ∈ NR := by
    intro v hv w hvw
    simp only [hR, hNR, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro hw; exact C.valid hvw (hv.trans hw.symm)
  have hRind : ∀ x ∈ R, ∀ y ∈ R, ¬ I.G.Adj x y := by
    intro x hx y hy hxy
    exact (Finset.mem_filter.mp (hnbR x hx y hxy)).2 (Finset.mem_filter.mp hy).2
  have hDV : ∑ x, d x = ∑ b : Fin 3, ∑ x ∈ Finset.univ.filter (fun x => C x = b), d x :=
    (Finset.sum_fiberwise Finset.univ C d).symm
  have hD3 : ∑ x, d x ≤ 3 * ∑ x ∈ R, d x := by
    rw [hDV, Fin.sum_univ_three]
    have h0 := ha 0 (Finset.mem_univ _)
    have h1 := ha 1 (Finset.mem_univ _)
    have h2 := ha 2 (Finset.mem_univ _)
    simp only [hR] at h0 h1 h2 ⊢
    linarith
  have hsplit : ∑ x, d x = ∑ x ∈ R, d x + ∑ x ∈ NR, d x :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => C x = a) d).symm
  have hDpos : 0 < ∑ x, d x := by
    have h1 : (I.n : ℝ) * Δ ≤ ∑ x, d x := by
      have := Finset.card_nsmul_le_sum Finset.univ d Δ (fun x _ => hdΔ x)
      simpa using this
    have : (1 : ℝ) ≤ I.n := by exact_mod_cast hn
    nlinarith only [h1, this, hΔ1]
  have hDR : 0 < ∑ x ∈ R, d x := by linarith
  have hDNR : ∑ x ∈ NR, d x ≤ 2 * ∑ x ∈ R, d x := by linarith
  have hr0 : ∑ w ∈ NR, (deg I R w : ℝ) = ∑ x ∈ R, d x := by
    rw [← swap_deg I R NR]
    refine Finset.sum_congr rfl fun v hv => ?_
    have : deg I NR v = deg I Finset.univ v := by
      unfold deg nbIn
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hnbR v hv w h, h⟩⟩
    simp only [hd, this]
  -- Step A: a good global-degree bin (Lemma 10)
  set g : Fin I.n → ℕ := fun w => bidx m (deg I Finset.univ w) with hg
  set BA := NR.image g with hBA
  have hBAcard : (BA.card : ℝ) ≤ k :=
    card_image_bidx NR (fun w => deg I Finset.univ w) hm1
      (fun w _ => ⟨hdeg1 w, deg_le_n I _ w⟩)
  set redA : ℕ → ℝ := fun j => ∑ w ∈ NR.filter (fun w => g w = j), (deg I R w : ℝ) with hredA
  set totA : ℕ → ℝ := fun j => ∑ w ∈ NR.filter (fun w => g w = j), d w with htotA
  have hsumA : ∑ j ∈ BA, redA j = ∑ w ∈ NR, (deg I R w : ℝ) :=
    Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem g hw) _
  have hsumA' : ∑ j ∈ BA, totA j = ∑ w ∈ NR, d w :=
    Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem g hw) _
  obtain ⟨j0, hj0B, hA1, hA2⟩ := boxes BA redA totA δ k hδ0.le (by linarith)
    (fun j _ => Finset.sum_nonneg fun w _ => by positivity)
    (fun j _ => Finset.sum_le_sum fun w _ => by
      simp only [hd]; exact_mod_cast deg_mono I (Finset.subset_univ R) w)
    (by rw [hsumA, hr0]; exact hDR) hBAcard
  rw [hsumA, hr0] at hA1 hA2
  rw [hsumA'] at hA2
  set I0 := NR.filter (fun w => g w = j0) with hI0
  have hredA0 : redA j0 = ∑ w ∈ I0, (deg I R w : ℝ) := rfl
  have htotA0 : totA j0 = ∑ w ∈ I0, d w := rfl
  have hredA_nn : 0 ≤ redA j0 := Finset.sum_nonneg fun w _ => by positivity
  have hA3 : (1 - δ) * totA j0 ≤ 2 * redA j0 := by
    have h1 : (1 - δ) * (∑ x ∈ R, d x) * totA j0 ≤ 2 * (∑ x ∈ R, d x) * redA j0 := by
      have := mul_le_mul_of_nonneg_right hDNR hredA_nn
      linarith
    have h2 : (∑ x ∈ R, d x) * ((1 - δ) * totA j0) ≤ (∑ x ∈ R, d x) * (2 * redA j0) := by
      linarith
    exact le_of_mul_le_mul_left h2 hDR
  have hredA_pos : 0 < redA j0 := by
    have : 0 < δ * (∑ x ∈ R, d x) / k := by positivity
    linarith
  -- Step B: discard red vertices with few neighbours in I0
  set τ : ℝ := δ ^ 2 * Δ / k with hτ
  have hτ0 : 0 < τ := by positivity
  set R' := R.filter (fun v => τ ≤ (deg I I0 v : ℝ)) with hR'
  have hR'R : R' ⊆ R := Finset.filter_subset _ _
  have hredB : redA j0 = ∑ v ∈ R, (deg I I0 v : ℝ) := by
    rw [hredA0]; exact (swap_deg I R I0).symm
  have hsplitB := Finset.sum_filter_add_sum_filter_not R (fun v => τ ≤ (deg I I0 v : ℝ))
    (fun v => (deg I I0 v : ℝ))
  have hsmall : ∑ v ∈ R.filter (fun v => ¬ τ ≤ (deg I I0 v : ℝ)), (deg I I0 v : ℝ) ≤
      (R.card : ℝ) * τ := by
    have := Finset.sum_le_card_nsmul (R.filter (fun v => ¬ τ ≤ (deg I I0 v : ℝ)))
      (fun v => (deg I I0 v : ℝ)) τ
      (fun v hv => le_of_lt (not_le.mp (Finset.mem_filter.mp hv).2))
    rw [nsmul_eq_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_filter_le _ _) hτ0.le)
  have hRΔ : (R.card : ℝ) * Δ ≤ ∑ x ∈ R, d x := by
    have := Finset.card_nsmul_le_sum R d Δ (fun x _ => hdΔ x); simpa using this
  have hRτ : (R.card : ℝ) * τ ≤ δ * redA j0 := by
    calc (R.card : ℝ) * τ = δ ^ 2 / k * ((R.card : ℝ) * Δ) := by rw [hτ]; ring
      _ ≤ δ ^ 2 / k * (∑ x ∈ R, d x) := mul_le_mul_of_nonneg_left hRΔ (by positivity)
      _ = δ * (δ * (∑ x ∈ R, d x) / k) := by ring
      _ ≤ δ * redA j0 := mul_le_mul_of_nonneg_left hA1 hδ0.le
  set D' := ∑ v ∈ R', (deg I I0 v : ℝ) with hD'
  have hD'ge : (1 - δ) * redA j0 ≤ D' := by
    have : redA j0 = D' + ∑ v ∈ R.filter (fun v => ¬ τ ≤ (deg I I0 v : ℝ)), (deg I I0 v : ℝ) := by
      rw [hredB, hD', hR']; exact hsplitB.symm
    linarith
  have hD'pos : 0 < D' := by
    have : 0 < (1 - δ) * redA j0 := mul_pos (by linarith) hredA_pos
    linarith
  have hR'ne : R'.Nonempty := by
    rcases R'.eq_empty_or_nonempty with h | h
    · rw [hD', h, Finset.sum_empty] at hD'pos; exact absurd hD'pos (lt_irrefl 0)
    · exact h
  have hI0ne : I0.Nonempty := by
    rcases I0.eq_empty_or_nonempty with h | h
    · rw [hredA0, h, Finset.sum_empty] at hredA_pos; exact absurd hredA_pos (lt_irrefl 0)
    · exact h
  -- bin bounds on I0
  set Lb : ℝ := ((binLo m j0 : ℚ) : ℝ) with hLb
  have hLb0 : 0 < Lb := by rw [hLb]; exact_mod_cast binLo_pos m j0
  have hI0bin : ∀ w ∈ I0, Lb ≤ d w ∧ d w < Lb * (1 + δ) := by
    intro w hw
    have hb : inBin m j0 (deg I Finset.univ w) :=
      (inBin_iff hm1).mpr ⟨hdeg1 w, (Finset.mem_filter.mp hw).2⟩
    exact inBin_real hb
  -- Step C: averaging (Theorem 7, claim 2)
  set X := ∑ w ∈ I0, (deg I R' w : ℝ) ^ 2 with hX
  set Y := ∑ w ∈ I0, (deg I R' w : ℝ) * d w with hY
  have hD'I : D' = ∑ w ∈ I0, (deg I R' w : ℝ) := swap_deg I R' I0
  have hCS : (∑ w ∈ I0, (deg I R' w : ℝ)) ^ 2 ≤ (I0.card : ℝ) * X :=
    sq_sum_le_card_mul_sum_sq
  rw [← hD'I] at hCS
  have hYle : Y ≤ Lb * (1 + δ) * D' := by
    rw [hD'I, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    have := (hI0bin w hw).2
    have h0 : (0 : ℝ) ≤ deg I R' w := by positivity
    have := mul_le_mul_of_nonneg_left this.le h0
    linarith only [this]
  have htotLb : Lb * (I0.card : ℝ) ≤ totA j0 := by
    rw [htotA0]
    have := Finset.card_nsmul_le_sum I0 d Lb (fun w hw => (hI0bin w hw).1)
    rw [nsmul_eq_mul] at this; linarith
  have hcard0 : (0 : ℝ) < I0.card := by exact_mod_cast hI0ne.card_pos
  have hXge : (1 - δ) ^ 2 / 2 * Lb * D' ≤ X := by
    have h1 : (1 - δ) ^ 2 / 2 * Lb * (I0.card : ℝ) ≤ D' := by
      have := mul_le_mul_of_nonneg_left hA3 (show (0:ℝ) ≤ 1 - δ by linarith)
      have h := mul_le_mul_of_nonneg_left htotLb (sq_nonneg (1 - δ))
      linarith only [h, this, hD'ge]
    have h2 : (I0.card : ℝ) * ((1 - δ) ^ 2 / 2 * Lb * D') ≤ (I0.card : ℝ) * X := by
      have := mul_le_mul_of_nonneg_right h1 hD'pos.le
      linarith only [this, hCS]
    exact le_of_mul_le_mul_left h2 hcard0
  set κ : ℝ := (1 - 3 * δ) / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hκY : κ * Y ≤ X := by
    have h1 : κ * Y ≤ κ * (Lb * (1 + δ) * D') := mul_le_mul_of_nonneg_left hYle hκ0.le
    have h2 : κ * (Lb * (1 + δ)) ≤ (1 - δ) ^ 2 / 2 * Lb := by
      rw [hκ]; nlinarith only [mul_nonneg hLb0.le (sq_nonneg δ)]
    have h3 := mul_le_mul_of_nonneg_right h2 hD'pos.le
    linarith only [h1, h3, hXge]
  have hXs : ∑ v ∈ R', ∑ w ∈ nbIn I I0 v, (deg I R' w : ℝ) = X := by
    rw [swap_sum I R' I0 (fun w => (deg I R' w : ℝ)), hX]
    exact Finset.sum_congr rfl fun w _ => (sq _).symm
  have hYs : ∑ v ∈ R', ∑ w ∈ nbIn I I0 v, d w = Y := by
    rw [swap_sum I R' I0 d, hY]
    exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  have key : ∑ v ∈ R', κ * ∑ w ∈ nbIn I I0 v, d w ≤
      ∑ v ∈ R', ∑ w ∈ nbIn I I0 v, (deg I R' w : ℝ) := by
    rw [← Finset.mul_sum, hXs, hYs]; exact hκY
  obtain ⟨v, hvR', hv⟩ := Finset.exists_le_of_sum_le hR'ne key
  have hvR : v ∈ R := hR'R hvR'
  set S := nbIn I I0 v with hS
  have hSτ : τ ≤ (S.card : ℝ) := (Finset.mem_filter.mp hvR').2
  set DS := ∑ s ∈ S, d s with hDS
  set DRS := ∑ s ∈ S, (deg I R s : ℝ) with hDRS
  have hDRS_ge : κ * DS ≤ DRS := by
    refine hv.trans (Finset.sum_le_sum fun w _ => ?_)
    exact_mod_cast deg_mono I hR'R w
  have hDS_ge : Δ * (S.card : ℝ) ≤ DS := by
    have := Finset.card_nsmul_le_sum S d Δ (fun x _ => hdΔ x)
    rw [nsmul_eq_mul] at this; linarith
  have hScard0 : 0 < (S.card : ℝ) := lt_of_lt_of_le hτ0 hSτ
  have hDS0 : 0 < DS := by nlinarith only [hDS_ge, hΔ1, hScard0]
  have hDRS0 : 0 < DRS := lt_of_lt_of_le (mul_pos hκ0 hDS0) hDRS_ge
  -- Step D: a good S-degree bin (Theorem 8)
  set f : Fin I.n → ℕ := fun w => deg I S w with hf
  set X2 := Finset.univ.filter (fun w => 1 ≤ f w) with hX2
  set h2 : Fin I.n → ℕ := fun w => bidx m (f w) with hh2
  set B2 := X2.image h2 with hB2
  have hB2card : (B2.card : ℝ) ≤ k :=
    card_image_bidx X2 f hm1 (fun w hw => ⟨(Finset.mem_filter.mp hw).2, deg_le_n I S w⟩)
  set redD : ℕ → ℝ := fun i => ∑ w ∈ X2.filter (fun w => h2 w = i),
    (if C w = a then (f w : ℝ) else 0) with hredD
  set totD : ℕ → ℝ := fun i => ∑ w ∈ X2.filter (fun w => h2 w = i), (f w : ℝ) with htotD
  have hX2full : ∀ (F : Fin I.n → ℝ), (∀ w, f w = 0 → F w = 0) → ∑ w ∈ X2, F w = ∑ w, F w := by
    intro F hF
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => hF w ?_
    simp only [hX2, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw
    omega
  have hsumD : ∑ i ∈ B2, redD i = DRS := by
    rw [Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem h2 hw)]
    rw [hX2full _ (fun w hw => by simp [hw]), ← Finset.sum_filter, hDRS]
    exact (swap_deg I S R).symm
  have hsumD' : ∑ i ∈ B2, totD i = DS := by
    rw [Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem h2 hw)]
    rw [hX2full _ (fun w hw => by simp [hw]), hDS]
    exact (swap_deg I S Finset.univ).symm
  obtain ⟨i0, hi0B, hD1, hD2⟩ := boxes B2 redD totD δ k hδ0.le (by linarith)
    (fun i _ => Finset.sum_nonneg fun w _ => by split_ifs <;> positivity)
    (fun i _ => Finset.sum_le_sum fun w _ => by split_ifs <;> simp)
    (by rw [hsumD]; exact hDRS0) hB2card
  rw [hsumD] at hD1 hD2
  rw [hsumD'] at hD2
  set T := Finset.univ.filter (fun w => inBin m i0 (f w)) with hT
  have hXT : X2.filter (fun w => h2 w = i0) = T := by
    ext w
    simp only [hX2, hT, hh2, Finset.mem_filter, Finset.mem_univ, true_and, inBin_iff hm1]
  have htotT : totD i0 = ∑ w ∈ T, (f w : ℝ) := by rw [htotD]; dsimp only; rw [hXT]
  set Rt := T.filter (fun w => C w = a) with hRt
  have hredT : redD i0 = ∑ w ∈ Rt, (f w : ℝ) := by
    rw [hredD]; dsimp only; rw [hXT, hRt, ← Finset.sum_filter]
  set Lb2 : ℝ := ((binLo m i0 : ℚ) : ℝ) with hLb2
  have hLb20 : 0 < Lb2 := by rw [hLb2]; exact_mod_cast binLo_pos m i0
  have hTbin : ∀ w ∈ T, Lb2 ≤ f w ∧ (f w : ℝ) < Lb2 * (1 + δ) := by
    intro w hw; exact inBin_real (Finset.mem_filter.mp hw).2
  have hredT_le : redD i0 ≤ Lb2 * (1 + δ) * (Rt.card : ℝ) := by
    rw [hredT]
    have := Finset.sum_le_card_nsmul Rt (fun w => (f w : ℝ)) (Lb2 * (1 + δ))
      (fun w hw => (hTbin w (Finset.mem_filter.mp hw).1).2.le)
    rw [nsmul_eq_mul] at this; linarith
  have htotT_ge : Lb2 * (T.card : ℝ) ≤ totD i0 := by
    rw [htotT]
    have := Finset.card_nsmul_le_sum T (fun w => (f w : ℝ)) Lb2 (fun w hw => (hTbin w hw).1)
    rw [nsmul_eq_mul] at this; linarith
  have htot_nn : 0 ≤ totD i0 := Finset.sum_nonneg fun w _ => by positivity
  have hD3 : (1 - δ) * κ * totD i0 ≤ redD i0 := by
    have h1 : (1 - δ) * (κ * DS) * totD i0 ≤ (1 - δ) * DRS * totD i0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDRS_ge (by linarith only [hδs])) htot_nn
    have h2 : DS * ((1 - δ) * κ * totD i0) ≤ DS * redD i0 := by linarith only [h1, hD2]
    exact le_of_mul_le_mul_left h2 hDS0
  have hRt : (1 / 2 : ℝ) * (1 - 5 * δ) * (T.card : ℝ) ≤ (Rt.card : ℝ) := by
    have h1 : (1 - δ) * κ * (Lb2 * (T.card : ℝ)) ≤ Lb2 * (1 + δ) * (Rt.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left htotT_ge
        (show (0:ℝ) ≤ (1 - δ) * κ from mul_nonneg (by linarith only [hδs]) hκ0.le)
      linarith only [this, hredT_le, hD3]
    have h2 : (1 - δ) * κ * (T.card : ℝ) ≤ (1 + δ) * (Rt.card : ℝ) := by
      have h3 : Lb2 * ((1 - δ) * κ * (T.card : ℝ)) ≤ Lb2 * ((1 + δ) * (Rt.card : ℝ)) := by
        linarith only [h1]
      exact le_of_mul_le_mul_left h3 hLb20
    have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    have h4 : (1 + δ) * ((1 / 2 : ℝ) * (1 - 5 * δ) * (T.card : ℝ)) ≤
        (1 - δ) * κ * (T.card : ℝ) := by
      rw [hκ]; nlinarith only [mul_nonneg hT0 (sq_nonneg δ)]
    have h5 : (1 + δ) * ((1 / 2 : ℝ) * (1 - 5 * δ) * (T.card : ℝ)) ≤ (1 + δ) * (Rt.card : ℝ) :=
      h4.trans h2
    exact le_of_mul_le_mul_left h5 (by linarith only [hδ0])
  -- identify the triple
  have hS1 : (tripleSets I P v i0 j0).1 = S := by
    simp only [tripleSets, hP]
    ext w
    simp only [nb, nbIn, hS, hI0, hNR, Finset.mem_filter, Finset.mem_univ, true_and,
      inBin_iff hm1, hg]
    constructor
    · rintro ⟨hvw, -, hb⟩
      exact ⟨⟨(Finset.mem_filter.mp (hnbR v hvR w hvw)).2, hb⟩, hvw⟩
    · rintro ⟨⟨-, hb⟩, hvw⟩
      exact ⟨hvw, hdeg1 w, hb⟩
  have hS2 : (tripleSets I P v i0 j0).2 = T := by
    have : (tripleSets I P v i0 j0).2 =
        Finset.univ.filter (fun w => inBin P.binM i0 (deg I (tripleSets I P v i0 j0).1 w)) := rfl
    rw [this, hS1, hP]
  have hmem : (v, i0, j0) ∈ tripleList I P := by
    have hj0 : j0 < numBins P I.n := by
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hj0B
      have h1 := bidx_le_mul hm1 (hdeg1 w)
      have h2 := deg_le_n I Finset.univ w
      simp only [numBins, hP]
      have : g w ≤ m * I.n := le_trans (by simpa [hg] using h1) (Nat.mul_le_mul_left m h2)
      rw [← hw]; exact Nat.lt_succ_of_le (this.trans (Nat.mul_le_mul_left m (Nat.le_succ _)))
    have hi0 : i0 < numBins P I.n := by
      obtain ⟨w, hw, hw2⟩ := Finset.mem_image.mp hi0B
      have h1 := bidx_le_mul hm1 (Finset.mem_filter.mp hw).2
      have hle2 := deg_le_n I S w
      simp only [numBins, hP]
      have : h2 w ≤ m * I.n := le_trans (by simpa [hh2, hf] using h1) (Nat.mul_le_mul_left m hle2)
      rw [← hw2]; exact Nat.lt_succ_of_le (this.trans (Nat.mul_le_mul_left m (Nat.le_succ _)))
    simp only [tripleList, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange]
    exact ⟨v, trivial, i0, hi0, j0, hj0, rfl⟩
  refine ⟨(v, i0, j0), hmem, ?_⟩
  dsimp only
  rw [hS1, hS2]
  refine ⟨?_, ?_, Rt, Finset.filter_subset _ _, ?_, ?_⟩
  · have := arith1 (m : ℝ) L Δ hmR hL2 (by linarith)
    exact this.trans hSτ
  · have h1 := arith2 (m : ℝ) L Δ (S.card : ℝ) hmR hL2 (by linarith) hScard0.le
    refine h1.trans ?_
    show δ * κ * (Δ * (S.card : ℝ)) / k ≤ _
    have hE : (edgeCount I S T : ℝ) = totD i0 := by
      rw [htotT, edgeCount]; push_cast; rfl
    rw [hE]
    have hredle : redD i0 ≤ totD i0 := by
      rw [hredT, htotT]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun w _ _ => by positivity)
    calc δ * κ * (Δ * (S.card : ℝ)) / k ≤ δ * (κ * DS) / k := by
          rw [mul_assoc]
          apply div_le_div_of_nonneg_right _ hk0.le
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDS_ge hκ0.le) hδ0.le
      _ ≤ δ * DRS / k := by
          apply div_le_div_of_nonneg_right _ hk0.le
          exact mul_le_mul_of_nonneg_left hDRS_ge hδ0.le
      _ ≤ redD i0 := hD1
      _ ≤ totD i0 := hredle
  · intro x hx y hy
    exact hRind x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
  · have e : (5 : ℝ) / (m : ℝ) = 5 * δ := by rw [hδ]; ring
    rw [e]; exact hRt

end RecGaussColoring.Main.DN4

open RecGaussColoring.Main RecGaussColoring.Main.DN in
theorem solution (m : ℕ) (hm : 20 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Prm) (I : Graph3), P.binM = m → ThreeColorable I → 0 < minDeg I →
      ∃ x ∈ tripleList I P,
        c * (minDeg I : ℝ) / Real.log ((I.n : ℝ) + 2) ^ 2 ≤ ((tripleSets I P x.1 x.2.1 x.2.2).1.card : ℝ) ∧
        c * ((tripleSets I P x.1 x.2.1 x.2.2).1.card : ℝ) * (minDeg I : ℝ) / Real.log ((I.n : ℝ) + 2) ^ 2 ≤
          (edgeCount I (tripleSets I P x.1 x.2.1 x.2.2).1 (tripleSets I P x.1 x.2.1 x.2.2).2 : ℝ) ∧
        ∃ R ⊆ (tripleSets I P x.1 x.2.1 x.2.2).2, Independent I R ∧
          (1 / 2 : ℝ) * (1 - 5 / (m : ℝ)) * ((tripleSets I P x.1 x.2.1 x.2.2).2.card : ℝ) ≤ (R.card : ℝ) :=
  ⟨1 / (8 * (m : ℝ) ^ 2 * ((m : ℝ) + 3)), by positivity,
    fun P I hP h3 hΔ => RecGaussColoring.Main.DN4.core m hm P I hP h3 hΔ⟩
