-- Prove2me | solution 1 for RandRegSparse.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:00:37.94761+00:00
-- url     : https://prove2.me/submissions/03010fa0-4862-466e-89c7-99c989948f2a

import Mathlib
import Definitions.hex_23.hex_73.Def_RandRegSparse_ExcessLoss
import Theorems.hex_71.hex_85.Thm_RandRegSparse_theorem_3_4_transfer
import Theorems.hex_d1.hex_b9.Thm_RandRegSparse_proposition_3_5_ge

namespace RandRegSparse.L38

open RandRegSparse

/-- The set of LP values. -/
def vals {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x : Fin n → Fin n → ℝ, IsFeasibleFlow E D x ∧ v = ∑ i, ∑ j, x i j}

lemma fulfilled_eq {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) :
    fulfilled E D = sSup (vals E D) := rfl

lemma val_le_n {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ n := by
  calc ∑ i, ∑ j, x i j ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hx.2.2.1 i)
    _ = n := by simp

lemma val_le_sum {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ ∑ j, D j := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ => hx.2.2.2 j)

lemma zero_feasible {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    IsFeasibleFlow E D (fun _ _ => 0) := by
  refine ⟨fun _ _ => le_refl _, fun _ _ _ => rfl, fun i => by simp, fun j => by simpa using hD j⟩

lemma vals_nonempty {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    (vals E D).Nonempty := ⟨_, _, zero_feasible E hD, rfl⟩

lemma vals_bdd {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) :
    BddAbove (vals E D) := by
  refine ⟨n, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  exact val_le_n hx

lemma le_fulfilled {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ fulfilled E D :=
  le_csSup (vals_bdd E D) ⟨x, hx, rfl⟩

lemma fulfilled_le {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    {b : ℝ} (hb : ∀ x, IsFeasibleFlow E D x → ∑ i, ∑ j, x i j ≤ b) : fulfilled E D ≤ b :=
  csSup_le (vals_nonempty E hD) (by rintro v ⟨x, hx, rfl⟩; exact hb x hx)

lemma fulfilled_nonneg {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    0 ≤ fulfilled E D := by
  have := le_fulfilled (zero_feasible E hD)
  simpa using this

/-- `z(K_{n,n}, D) = min(n, ∑ D)`. -/
lemma fulfilled_top {n : ℕ} {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    fulfilled (fun _ _ => True) D = min (n : ℝ) (∑ j, D j) := by
  apply le_antisymm
  · exact fulfilled_le hD (fun x hx => le_min (val_le_n hx) (val_le_sum hx))
  · set T := ∑ j, D j with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun j _ => hD j)
    rcases eq_or_lt_of_le hT0 with h0 | hpos
    · rw [← h0, min_eq_right (Nat.cast_nonneg n)]
      exact fulfilled_nonneg _ hD
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.cast_zero]
      exact le_trans (min_le_left _ _) (fulfilled_nonneg _ hD)
    set m := min (n : ℝ) T with hm
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hm0 : 0 ≤ m := le_min hnr.le hT0
    let x : Fin n → Fin n → ℝ := fun _ j => D j * m / (n * T)
    have hfeas : IsFeasibleFlow (fun _ _ => True) D x := by
      refine ⟨fun i j => ?_, fun i j h => absurd trivial h, fun i => ?_, fun j => ?_⟩
      · exact div_nonneg (mul_nonneg (hD j) hm0) (mul_nonneg hnr.le hT0)
      · have : ∑ j, x i j = m / n := by
          simp only [x, ← Finset.sum_div, ← Finset.sum_mul, ← hT]
          field_simp
        rw [this, div_le_one hnr]; exact min_le_left _ _
      · have : ∑ i, x i j = D j * (m / T) := by
          simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
        rw [this]
        have : m / T ≤ 1 := by rw [div_le_one hpos]; exact min_le_right _ _
        nlinarith [hD j]
    have hval : ∑ i, ∑ j, x i j = m := by
      simp only [x, ← Finset.sum_div, ← Finset.sum_mul, ← hT, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [← hval]; exact le_fulfilled hfeas

/-- Monotonicity of `z(G, ·)`. -/
lemma fulfilled_mono {n : ℕ} (E : Fin n → Fin n → Prop) {D D' : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    (hle : ∀ j, D j ≤ D' j) : fulfilled E D ≤ fulfilled E D' :=
  fulfilled_le hD (fun x hx =>
    le_fulfilled ⟨hx.1, hx.2.1, hx.2.2.1, fun j => (hx.2.2.2 j).trans (hle j)⟩)

/-- (A.16): `z(G, D) − z(G, D') ≤ ∑ (D − D')` for `0 ≤ D' ≤ D`, by column scaling. -/
lemma fulfilled_sub_le {n : ℕ} (E : Fin n → Fin n → Prop) {D D' : Fin n → ℝ}
    (h : ∀ j, 0 ≤ D' j ∧ D' j ≤ D j) :
    fulfilled E D ≤ fulfilled E D' + ∑ j, (D j - D' j) := by
  have hD : ∀ j, 0 ≤ D j := fun j => (h j).1.trans (h j).2
  apply fulfilled_le hD
  intro x hx
  set c : Fin n → ℝ := fun j => ∑ i, x i j with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg (fun i _ => hx.1 i j)
  let s : Fin n → ℝ := fun j => if c j ≤ D' j then 1 else D' j / c j
  have hs0 : ∀ j, 0 ≤ s j := by
    intro j; simp only [s]; split_ifs
    · norm_num
    · exact div_nonneg (h j).1 (hc0 j)
  have hs1 : ∀ j, s j ≤ 1 := by
    intro j; simp only [s]; split_ifs with hj
    · exact le_refl _
    · push_neg at hj
      rw [div_le_one ((h j).1.trans_lt hj)]; exact hj.le
  have hcs : ∀ j, c j * s j = min (c j) (D' j) := by
    intro j; simp only [s]; split_ifs with hj
    · rw [mul_one, min_eq_left hj]
    · push_neg at hj
      have : c j ≠ 0 := ((h j).1.trans_lt hj).ne'
      rw [min_eq_right hj.le]; field_simp
  let x' : Fin n → Fin n → ℝ := fun i j => x i j * s j
  have hfeas : IsFeasibleFlow E D' x' := by
    refine ⟨fun i j => mul_nonneg (hx.1 i j) (hs0 j), fun i j hE => by simp [x', hx.2.1 i j hE],
      fun i => ?_, fun j => ?_⟩
    · calc ∑ j, x' i j ≤ ∑ j, x i j :=
            Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (hx.1 i j) (hs1 j))
        _ ≤ 1 := hx.2.2.1 i
    · have : ∑ i, x' i j = c j * s j := by simp [x', c, Finset.sum_mul]
      rw [this, hcs]; exact min_le_right _ _
  have h1 := le_fulfilled hfeas
  have hval : ∑ i, ∑ j, x' i j = ∑ j, min (c j) (D' j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hcs]; simp [x', c, Finset.sum_mul]
  have hval0 : ∑ i, ∑ j, x i j = ∑ j, c j := by rw [Finset.sum_comm]
  have hmin : ∀ j, c j - (D j - D' j) ≤ min (c j) (D' j) := by
    intro j
    apply le_min
    · linarith [(h j).2]
    · linarith [hx.2.2.2 j]
  have : ∑ j, c j - ∑ j, (D j - D' j) ≤ ∑ j, min (c j) (D' j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum (fun j _ => hmin j)
  linarith

end RandRegSparse.L38
namespace RandRegSparse.S34

open RandRegSparse RandRegSparse.L38 MeasureTheory

variable {n : ℕ} {p : ℝ}

lemma dStar_nonneg (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t) (j : Fin n) : 0 ≤ dStar n p t j := by
  unfold dStar
  split_ifs
  · positivity
  · have h := Nat.floor_le (mul_nonneg ht hp.le)
    have : (⌊t * p⌋₊ : ℝ) / p ≤ t := by rw [div_le_iff₀ hp]; exact h
    linarith
  · exact le_refl _

lemma dStar_le (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t) (j : Fin n) : dStar n p t j ≤ 1 / p := by
  unfold dStar
  split_ifs
  · exact le_refl _
  · have h := Nat.lt_floor_add_one (t * p)
    have : t < (⌊t * p⌋₊ + 1 : ℝ) / p := by rw [lt_div_iff₀ hp]; exact h
    rw [add_div] at this; linarith
  · positivity

lemma dStar_mono (hp : 0 < p) {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') (j : Fin n) :
    dStar n p t j ≤ dStar n p t' j := by
  have ht' : 0 ≤ t' := ht.trans htt
  have hk : ⌊t * p⌋₊ ≤ ⌊t' * p⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right htt hp.le)
  have hnn := dStar_nonneg (n := n) hp ht' j
  unfold dStar at hnn ⊢
  by_cases h1 : (j : ℕ) < ⌊t * p⌋₊
  · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hk)]
  rw [if_neg h1]
  by_cases h2 : (j : ℕ) = ⌊t * p⌋₊
  · rw [if_pos h2]
    rcases lt_or_eq_of_le hk with hlt | heq
    · rw [if_pos (h2 ▸ hlt)]
      have h := Nat.lt_floor_add_one (t * p)
      have : t < (⌊t * p⌋₊ + 1 : ℝ) / p := by rw [lt_div_iff₀ hp]; exact h
      rw [add_div] at this; linarith
    · rw [if_neg (by omega), if_pos (h2.trans heq), ← heq]; linarith
  · rw [if_neg h2]; exact hnn

lemma sum_dStar_n (hp0 : 0 < p) (hp1 : p < 1) : ∑ j, dStar n p n j = n := by
  have hpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set k := ⌊(n : ℝ) * p⌋₊ with hk
  have hkn : k ≤ n := by
    rw [hk]; apply Nat.floor_le_of_le
    calc (n : ℝ) * p ≤ n * 1 := mul_le_mul_of_nonneg_left hp1.le hpos
      _ = n := mul_one _
  have hpoint : ∀ j : Fin n, dStar n p n j =
      (if (j : ℕ) < k then 1 / p else 0) + (if (j : ℕ) = k then (n : ℝ) - k / p else 0) := by
    intro j; unfold dStar; rw [← hk]
    by_cases h1 : (j : ℕ) < k
    · rw [if_pos h1, if_pos h1, if_neg (by omega)]; ring
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : (j : ℕ) = k
      · rw [if_pos h2]; simp [h2]
      · rw [if_neg h2]; simp [h2]
  rw [Finset.sum_congr rfl (fun j _ => hpoint j)]
  rw [Fin.sum_univ_eq_sum_range
    (fun m => (if m < k then 1 / p else 0) + (if m = k then (n : ℝ) - k / p else 0)) n]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) k (fun _ => (n : ℝ) - k / p)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hf : (Finset.range n).filter (· < k) = Finset.range k := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf, Finset.card_range, nsmul_eq_mul]
  by_cases hkn' : k < n
  · rw [if_pos (Finset.mem_range.2 hkn')]; ring
  · rw [if_neg (by simpa using hkn')]
    have hk' : k = n := le_antisymm hkn (not_lt.1 hkn')
    rw [hk']
    -- k = ⌊n p⌋ = n forces p ≥ 1, impossible unless n = 0
    have h := Nat.floor_le (mul_nonneg hpos hp0.le)
    rw [← hk, hk'] at h
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have : (n : ℝ) ≤ n * p := h
      have hn : (0 : ℝ) < n := by exact_mod_cast h0
      nlinarith

lemma dStar_mem_slice (hp0 : 0 < p) (hp1 : p < 1) : dStar n p n ∈ slice n p n :=
  ⟨fun j => ⟨dStar_nonneg hp0 (Nat.cast_nonneg n) j, dStar_le hp0 (Nat.cast_nonneg n) j⟩,
    sum_dStar_n hp0 hp1⟩

lemma bcmProb_mono {n d : ℕ} {A B : BiConfig n d → Prop} (h : ∀ σ, A σ → B σ) :
    bcmProb A ≤ bcmProb B := by
  classical
  unfold bcmProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun σ hσ => Finset.mem_filter.2
    ⟨Finset.mem_univ _, h σ (Finset.mem_filter.1 hσ).2⟩)

lemma bcmProb_compl {n d : ℕ} (A : BiConfig n d → Prop) :
    bcmProb (fun σ => ¬ A σ) = 1 - bcmProb A := by
  classical
  unfold bcmProb
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BiConfig n d))) A
  have hC : (0 : ℝ) < (Fintype.card (BiConfig n d) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Finset.card_univ] at h
  have h' : ((Finset.univ.filter A).card : ℝ) + ((Finset.univ.filter (fun σ => ¬ A σ)).card : ℝ) =
      Fintype.card (BiConfig n d) := by exact_mod_cast h
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hC.ne', add_comm]
  convert h' using 3
  exact congrArg Finset.card (Finset.filter_congr_decidable _ (fun σ => ¬ A σ) _)

/-- From the Bernoulli bound at supports of size `⌈np⌉` to the extreme point `D⋆(n)`
(footnote 3, p. 11). -/
lemma dstar_bound (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {ε' η : ℝ}
    (hB : ∀ V : Finset (Fin n), (n : ℝ) * p ≤ V.card →
      1 - η < bcmProb (fun σ : BiConfig n d => (1 - ε') * n ≤ fulfilled σ.Adj (bernoulliDemand p V))) :
    bcmProb (fun σ : BiConfig n d => ε' * n + 1 / p < flexLoss σ.Adj (dStar n p n)) ≤ η := by
  classical
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnp0 : 0 ≤ (n : ℝ) * p := mul_nonneg hn0 hp0.le
  set m := ⌈(n : ℝ) * p⌉₊ with hm
  have hmn : m ≤ n := by
    rw [hm]; apply Nat.ceil_le.2
    calc (n : ℝ) * p ≤ n * 1 := mul_le_mul_of_nonneg_left hp1.le hn0
      _ = n := mul_one _
  set V : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => (j : ℕ) < m) with hV
  have hVc : V.card = m := by
    rw [hV, Fin.card_filter_val_lt, min_eq_right hmn]
  have hVp : (n : ℝ) * p ≤ V.card := by rw [hVc]; exact Nat.le_ceil _
  have hVlt : (V.card : ℝ) < n * p + 1 := by rw [hVc]; exact Nat.ceil_lt_add_one hnp0
  set B : Fin n → ℝ := bernoulliDemand p V
  have hBnn : ∀ j, 0 ≤ B j := by
    intro j; simp only [B, bernoulliDemand]; split_ifs <;> positivity
  have hDnn : ∀ j, 0 ≤ dStar n p n j := fun j => dStar_nonneg hp0 hn0 j
  have hsumB : ∑ j, B j = V.card / p := by
    simp only [B, bernoulliDemand]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
  have hsumD := sum_dStar_n (n := n) hp0 hp1
  set k := ⌊(n : ℝ) * p⌋₊ with hk
  have hle : ∀ j, dStar n p n j ≤ B j := by
    intro j
    have hkm : k ≤ m := Nat.floor_le_ceil _
    unfold dStar
    rw [← hk]
    simp only [B, bernoulliDemand, hV, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : (j : ℕ) < k
    · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hkm)]
    rw [if_neg h1]
    by_cases h2 : (j : ℕ) = k
    · rw [if_pos h2]
      have hr1 : (n : ℝ) - k / p < 1 / p := by
        have h := Nat.lt_floor_add_one ((n : ℝ) * p)
        rw [← hk] at h
        have : (n : ℝ) < (k + 1 : ℝ) / p := by rw [lt_div_iff₀ hp0]; exact h
        rw [add_div] at this; linarith
      split_ifs with h3
      · exact hr1.le
      · -- j ∉ V: k ≥ m ≥ np, so the remainder is ≤ 0
        push_neg at h3
        have : (n : ℝ) * p ≤ k := by
          calc (n : ℝ) * p ≤ m := Nat.le_ceil _
            _ ≤ k := by exact_mod_cast (h2 ▸ h3)
        have : (n : ℝ) ≤ k / p := by rw [le_div_iff₀ hp0]; exact this
        linarith
    · rw [if_neg h2]; split_ifs <;> positivity
  -- the event inclusion
  have hsub : ∀ σ : BiConfig n d, ε' * n + 1 / p < flexLoss σ.Adj (dStar n p n) →
      ¬ (1 - ε') * n ≤ fulfilled σ.Adj B := by
    intro σ hσ hgood
    have hA16 := fulfilled_sub_le σ.Adj (D := B) (D' := dStar n p n) (fun j => ⟨hDnn j, hle j⟩)
    have hdiff : ∑ j, (B j - dStar n p n j) < 1 / p := by
      rw [Finset.sum_sub_distrib, hsumB, hsumD]
      have : (V.card : ℝ) / p < (n * p + 1) / p := div_lt_div_of_pos_right hVlt hp0
      rw [add_div, mul_div_assoc, div_self hp0.ne', mul_one] at this
      linarith
    unfold flexLoss at hσ
    rw [fulfilled_top hDnn, hsumD, min_self] at hσ
    linarith
  calc bcmProb (fun σ : BiConfig n d => ε' * n + 1 / p < flexLoss σ.Adj (dStar n p n))
      ≤ bcmProb (fun σ : BiConfig n d => ¬ (1 - ε') * n ≤ fulfilled σ.Adj B) := bcmProb_mono hsub
    _ = 1 - bcmProb (fun σ : BiConfig n d => (1 - ε') * n ≤ fulfilled σ.Adj B) := bcmProb_compl _
    _ ≤ η := by have := hB V hVp; linarith

end RandRegSparse.S34

namespace RandRegSparse.S34
variable {p : ℝ}
open RandRegSparse MeasureTheory

lemma exp_neg_le_four (x : ℝ) (hx : 0 < x) : Real.exp (-x) ≤ 24 / x ^ 4 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 4
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
  have : x ^ 4 ≤ 24 * Real.exp x := by
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 24)
    rwa [mul_div_cancel₀ _ (by norm_num : (24:ℝ) ≠ 0)] at this
  linarith

/-- The common final step: from the Bernoulli bound to the statement for `μ`. -/
lemma final_step (hp0 : 0 < p) (hp1 : p < 1) {n d : ℕ} (hn : 1 ≤ n) {ε' η T : ℝ} (hε' : 0 ≤ ε')
    (hB : ∀ V : Finset (Fin n), (n : ℝ) * p ≤ V.card →
      1 - η < bcmProb (fun σ : BiConfig n d => (1 - ε') * n ≤ fulfilled σ.Adj (bernoulliDemand p V)))
    (hT : 2 * (ε' * n + 1 / p) ≤ T) (hη : n * η / (ε' * n + 1 / p) ≤ 1 / n)
    (μ : Measure (Fin n → ℝ)) (hμ : IsBoundedDemand p μ) :
    1 - 1 / (n : ℝ) ≤ bcmProb (fun σ : BiConfig n d => expectedFlexLoss σ.Adj μ ≤ T) := by
  have ha : 0 < ε' * n + 1 / p := by positivity
  have h1 := dstar_bound (n := n) hp0 hp1 d hB
  have h2 := theorem_3_4_transfer p hp0 hp1 n d (ε' * n + 1 / p) η ha h1 μ hμ
  have h3 : bcmProb (fun σ : BiConfig n d => expectedFlexLoss σ.Adj μ ≤ 2 * (ε' * n + 1 / p)) ≤
      bcmProb (fun σ : BiConfig n d => expectedFlexLoss σ.Adj μ ≤ T) :=
    bcmProb_mono (fun σ h => h.trans hT)
  linarith

end RandRegSparse.S34

namespace RandRegSparse.S34
variable {p : ℝ}
open RandRegSparse MeasureTheory

theorem part_a (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
        (Real.log (1 / ε) + c₁ * Real.log (Real.log (1 / ε))) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
        ∀ μ : Measure (Fin n → ℝ), IsBoundedDemand p μ →
          1 - 1 / (n : ℝ) ≤
            bcmProb (fun σ : BiConfig n d => expectedFlexLoss σ.Adj μ ≤ ε * n) := by
  obtain ⟨ε₀B, hε₀B, c₁B, hc₁B, hB⟩ := proposition_3_5_ge p hp0 hp1
  have hLq : 0 < Real.log (1 / (1 - p)) := by
    apply Real.log_pos; rw [lt_div_iff₀ (by linarith)]; linarith
  set M := Real.exp (Real.exp (2 + c₁B)) with hM
  refine ⟨min ε₀B (1 / M), lt_min hε₀B (by positivity), c₁B + 1, by linarith, ?_⟩
  intro ε hε0 hε
  have hεB : ε < ε₀B := lt_of_lt_of_le hε (min_le_left _ _)
  have hεM : ε < 1 / M := lt_of_lt_of_le hε (min_le_right _ _)
  set L := Real.log (1 / ε) with hL
  have hL_big : Real.exp (2 + c₁B) < L := by
    rw [hL, Real.lt_log_iff_exp_lt (by positivity)]
    rw [lt_div_iff₀ hε0]
    rw [lt_div_iff₀ (Real.exp_pos _), ← hM] at hεM
    linarith [mul_comm ε M]
  have hL1 : 1 < L := lt_trans (by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)) hL_big
  set ε' := ε / 4 with hε'
  have hε'0 : 0 < ε' := by positivity
  set L' := Real.log (1 / ε') with hL'
  have hL'eq : L' = L + Real.log 4 := by
    rw [hL', hL, hε', one_div_div, add_comm, ← Real.log_mul (by norm_num) (one_div_ne_zero hε0.ne')]
    congr 1; ring
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4' : Real.log 4 ≤ 2 := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hL2 : 2 < L := by
    have : (2:ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
    have : Real.exp 2 ≤ Real.exp (2 + c₁B) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hL'1 : 1 < L' := by rw [hL'eq]; linarith
  set δ' := c₁B * Real.log L' / L' with hδ'
  have hlogL'pos : 0 < Real.log L' := Real.log_pos hL'1
  have hδ'pos : 0 < δ' := by positivity
  set κ := δ' * ε' * L' / 8 with hκ
  have hκpos : 0 < κ := by positivity
  -- the threshold N
  set N₀ : ℝ := max (4 / (p * ε)) (72 * p / κ ^ 4) with hN₀
  refine ⟨⌈N₀⌉₊ + 1, ?_⟩
  intro n hn d hd μ hμ
  have hn1 : 1 ≤ n := by omega
  have hnN : N₀ < n := by
    have := Nat.le_ceil N₀
    have : (⌈N₀⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  -- degree condition for Proposition 3.5
  have hdeg : (1 + δ') * L' / Real.log (1 / (1 - p)) ≤ (d : ℝ) := by
    refine le_trans ?_ hd
    apply div_le_div_of_nonneg_right _ hLq.le
    have e1 : (1 + δ') * L' = L' + c₁B * Real.log L' := by
      rw [hδ']; field_simp
    rw [e1, hL'eq]
    -- log (L + log 4) ≤ log 2 + log L ≤ 1 + log L, and log L ≥ 2 + c₁B
    have hlogL : 2 + c₁B < Real.log L := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]; exact hL_big
    have h2L : L + Real.log 4 ≤ 2 * L := by linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
    have hloglog : Real.log (L + Real.log 4) ≤ 1 + Real.log L := by
      calc Real.log (L + Real.log 4) ≤ Real.log (2 * L) :=
            Real.log_le_log (by linarith) h2L
        _ = Real.log 2 + Real.log L := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 1 + Real.log L := by linarith
    have := mul_le_mul_of_nonneg_left hloglog hc₁B.le
    nlinarith
  have hBn : ∀ V : Finset (Fin n), (n : ℝ) * p ≤ V.card →
      1 - 3 * n * Real.exp (-(δ' * n * ε' * L') / 8) <
        bcmProb (fun σ : BiConfig n d => (1 - ε') * n ≤ fulfilled σ.Adj (bernoulliDemand p V)) :=
    fun V hV => hB ε' hε'0 (by linarith) δ' (le_refl _) n hn1 V hV d hdeg
  apply final_step hp0 hp1 hn1 hε'0.le hBn
  · -- 2 (ε' n + 1/p) ≤ ε n
    have : 4 / (p * ε) < n := lt_of_le_of_lt (le_max_left _ _) hnN
    rw [div_lt_iff₀ (by positivity)] at this
    have e : 2 * (ε' * n + 1 / p) = ε * n / 2 + 2 / p := by rw [hε']; ring
    rw [e]
    have : 2 / p ≤ ε * n / 2 := by
      rw [div_le_iff₀ hp0]; nlinarith
    linarith
  · -- n η / a ≤ 1 / n
    have hexp : Real.exp (-(δ' * n * ε' * L') / 8) = Real.exp (-(κ * n)) := by
      congr 1; rw [hκ]; ring
    rw [hexp]
    have ha : 1 / p ≤ ε' * n + 1 / p := by have : 0 ≤ ε' * n := by positivity
                                           linarith
    have hapos : 0 < ε' * n + 1 / p := by positivity
    have hE := exp_neg_le_four (κ * n) (by positivity)
    have hnκ : 72 * p / κ ^ 4 < n := lt_of_le_of_lt (le_max_right _ _) hnN
    rw [div_lt_iff₀ (by positivity)] at hnκ
    rw [div_le_div_iff₀ hapos hnpos]
    -- n * (3 n e) * n ≤ a ; use a ≥ 1/p and e ≤ 24/(κn)^4
    have hE' : 3 * n ^ 3 * Real.exp (-(κ * n)) ≤ 1 / p := by
      calc 3 * (n : ℝ) ^ 3 * Real.exp (-(κ * n)) ≤ 3 * n ^ 3 * (24 / (κ * n) ^ 4) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ = 72 / (κ ^ 4 * n) := by field_simp; ring
        _ ≤ 1 / p := by
            rw [div_le_div_iff₀ (by positivity) hp0]; nlinarith
    calc (n : ℝ) * (3 * n * Real.exp (-(κ * n))) * n = 3 * n ^ 3 * Real.exp (-(κ * n)) := by ring
      _ ≤ 1 / p := hE'
      _ ≤ 1 * (ε' * n + 1 / p) := by linarith
  · exact hμ

end RandRegSparse.S34

namespace RandRegSparse.S34
variable {p : ℝ}
open RandRegSparse MeasureTheory

lemma exp_neg_three_log (x : ℝ) (hx : 0 < x) : Real.exp (-(3 * Real.log x)) = (1 / x) ^ 3 := by
  have h : Real.exp (Real.log x) = x := Real.exp_log hx
  rw [show -(3 * Real.log x) = -Real.log x + -Real.log x + -Real.log x by ring, Real.exp_add,
    Real.exp_add, Real.exp_neg, h]
  field_simp

set_option maxHeartbeats 1000000 in
theorem part_b (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ δ : ℝ, 0 < δ → ∀ ℓ : ℝ, 64 / δ + 2 / p ≤ ℓ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
        (1 + δ) * Real.log n / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
        ∀ μ : Measure (Fin n → ℝ), IsBoundedDemand p μ →
          1 - 1 / (n : ℝ) ≤
            bcmProb (fun σ : BiConfig n d => expectedFlexLoss σ.Adj μ ≤ ℓ) := by
  obtain ⟨ε₀B, hε₀B, c₁B, hc₁B, hB⟩ := proposition_3_5_ge p hp0 hp1
  intro δ hδ ℓ hℓ
  have hLq : 0 < Real.log (1 / (1 - p)) := by
    apply Real.log_pos; rw [lt_div_iff₀ (by linarith)]; linarith
  set c := ℓ / 2 - 1 / p with hc
  have hc32 : 32 / δ ≤ c := by
    rw [hc]
    have e1 : 64 / δ = 2 * (32 / δ) := by ring
    have e2 : 2 / p = 2 * (1 / p) := by ring
    linarith
  have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hc32
  have hδc : 32 ≤ δ * c := by rw [div_le_iff₀ hδ] at hc32; linarith
  have hℓpos : 0 < ℓ := by
    have : 0 < 2 / p := by positivity
    have : 0 < 64 / δ := by positivity
    linarith
  set K := 16 * c₁B / (7 * δ) + 1 with hK
  have hK1 : 1 ≤ K := by have : 0 ≤ 16 * c₁B / (7 * δ) := by positivity
                         linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  set A1 := c / ε₀B
  set A2 := c * Real.exp (12 * c ^ 3 / ℓ)
  set A3 := c * Real.exp (8 * (1 + δ) * |Real.log c| / δ)
  set A4 := c * Real.exp (16 * c₁B * Real.log K / (7 * δ))
  set N₀ := max (max A1 A2) (max A3 A4)
  refine ⟨⌈N₀⌉₊ + 1, ?_⟩
  intro n hn d hd μ hμ
  have hn1 : 1 ≤ n := by omega
  have hnN : N₀ < n := by
    have := Nat.le_ceil N₀
    have : (⌈N₀⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : A1 < n := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hnN
  have h2 : A2 < n := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hnN
  have h3 : A3 < n := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hnN
  have h4 : A4 < n := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hnN
  set ε' := c / n with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'B : ε' < ε₀B := by
    rw [hε', div_lt_iff₀ hnpos]
    have := h1; simp only [A1] at this; rw [div_lt_iff₀ hε₀B] at this; linarith
  set L' := Real.log (1 / ε') with hL'
  have hL'eq : L' = Real.log (n / c) := by rw [hL', hε', one_div_div]
  -- `L' ≥ x` whenever `c e^x < n`
  have hL'ge : ∀ x : ℝ, c * Real.exp x < n → x < L' := by
    intro x hx
    rw [hL'eq, Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hcpos]; linarith
  have hL2 : 12 * c ^ 3 / ℓ < L' := hL'ge _ h2
  have hL3 : 8 * (1 + δ) * |Real.log c| / δ < L' := hL'ge _ h3
  have hL4 : 16 * c₁B * Real.log K / (7 * δ) < L' := hL'ge _ h4
  have hL'pos : 0 < L' := lt_trans (by positivity) hL2
  have hlogn : Real.log n = L' + Real.log c := by
    rw [hL'eq, Real.log_div hnpos.ne' hcpos.ne']; ring
  set δ' := (1 + δ) * Real.log n / L' - 1 with hδ'
  have h1δ' : (1 + δ') * L' = (1 + δ) * Real.log n := by
    rw [hδ']; field_simp; ring
  -- δ' ≥ 7δ/8
  have hδ'big : 7 * δ / 8 ≤ δ' := by
    have key : (1 + 7 * δ / 8) * L' ≤ (1 + δ) * Real.log n := by
      rw [hlogn]
      have habs : -|Real.log c| ≤ Real.log c := neg_abs_le _
      have : 8 * (1 + δ) * |Real.log c| ≤ δ * L' := by
        rw [div_lt_iff₀ hδ] at hL3; linarith
      nlinarith
    rw [← h1δ'] at key
    have := le_of_mul_le_mul_right (by linarith : (1 + 7 * δ / 8) * L' ≤ (1 + δ') * L') hL'pos
    linarith
  -- δ' ≥ c₁ log log(1/ε') / log(1/ε')
  have hδ'cond : c₁B * Real.log L' / L' ≤ δ' := by
    have hlog : Real.log L' ≤ Real.log K + L' / K := by
      have := Real.log_le_sub_one_of_pos (div_pos hL'pos (by linarith : (0:ℝ) < K))
      rw [Real.log_div hL'pos.ne' (by linarith)] at this
      linarith
    have hK' : c₁B / K ≤ 7 * δ / 16 := by
      have hpos : 0 < 16 * c₁B / (7 * δ) := by positivity
      calc c₁B / K ≤ c₁B / (16 * c₁B / (7 * δ)) :=
            div_le_div_of_nonneg_left hc₁B.le hpos (by linarith)
        _ = 7 * δ / 16 := by field_simp
    have hL4' : c₁B * Real.log K / L' ≤ 7 * δ / 16 := by
      rw [div_le_iff₀ hL'pos]
      rw [div_lt_iff₀ (by positivity)] at hL4
      linarith
    calc c₁B * Real.log L' / L' ≤ c₁B * (Real.log K + L' / K) / L' := by
          apply div_le_div_of_nonneg_right _ hL'pos.le
          exact mul_le_mul_of_nonneg_left hlog hc₁B.le
      _ = c₁B * Real.log K / L' + c₁B / K := by field_simp
      _ ≤ 7 * δ / 16 + 7 * δ / 16 := add_le_add hL4' hK'
      _ ≤ δ' := by linarith
  have hdeg : (1 + δ') * L' / Real.log (1 / (1 - p)) ≤ (d : ℝ) := by rw [h1δ']; exact hd
  have hBn : ∀ V : Finset (Fin n), (n : ℝ) * p ≤ V.card →
      1 - 3 * n * Real.exp (-(δ' * n * ε' * L') / 8) <
        bcmProb (fun σ : BiConfig n d => (1 - ε') * n ≤ fulfilled σ.Adj (bernoulliDemand p V)) :=
    fun V hV => hB ε' hε'0 hε'B δ' hδ'cond n hn1 V hV d hdeg
  have hε'n : ε' * n = c := by rw [hε']; field_simp
  apply final_step hp0 hp1 hn1 hε'0.le hBn
  · rw [hε'n, hc]; linarith
  · rw [hε'n]
    have ha : c + 1 / p = ℓ / 2 := by rw [hc]; ring
    rw [ha]
    -- exponent estimate
    have hexp1 : Real.exp (-(δ' * n * ε' * L') / 8) ≤ Real.exp (-(3 * L')) * Real.exp (-(L' / 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have e : δ' * n * ε' * L' = δ' * c * L' := by rw [← hε'n]; ring
      rw [e]
      have h7 := mul_le_mul_of_nonneg_right hδ'big hcpos.le
      have : 28 ≤ δ' * c := by nlinarith
      have := mul_le_mul_of_nonneg_right this hL'pos.le
      linarith
    have hexp3 : Real.exp (-(3 * L')) = (c / n) ^ 3 := by
      rw [hL'eq, exp_neg_three_log _ (by positivity), one_div_div]
    have hexp2 : Real.exp (-(L' / 2)) ≤ ℓ / (6 * c ^ 3) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have h1 := Real.add_one_le_exp (L' / 2)
      have h2 := mul_le_mul_of_nonneg_left h1 hℓpos.le
      rw [div_lt_iff₀ hℓpos] at hL2
      linarith
    rw [div_le_div_iff₀ (by positivity) hnpos]
    calc (n : ℝ) * (3 * n * Real.exp (-(δ' * n * ε' * L') / 8)) * n
        ≤ n * (3 * n * (Real.exp (-(3 * L')) * Real.exp (-(L' / 2)))) * n := by gcongr
      _ = 3 * c ^ 3 * Real.exp (-(L' / 2)) := by rw [hexp3]; field_simp
      _ ≤ 3 * c ^ 3 * (ℓ / (6 * c ^ 3)) := by gcongr
      _ = 1 * (ℓ / 2) := by field_simp; ring
  · exact hμ

end RandRegSparse.S34

open RandRegSparse MeasureTheory in
theorem solution (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
        (Real.log (1 / ε) + c₁ * Real.log (Real.log (1 / ε))) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
        ∀ μ : Measure (Fin n → ℝ), IsBoundedDemand p μ →
          1 - 1 / (n : ℝ) ≤
            bcmProb (fun σ : BiConfig n d => expectedFlexLoss σ.Adj μ ≤ ε * n)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ ℓ : ℝ, 64 / δ + 2 / p ≤ ℓ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
        (1 + δ) * Real.log n / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
        ∀ μ : Measure (Fin n → ℝ), IsBoundedDemand p μ →
          1 - 1 / (n : ℝ) ≤
            bcmProb (fun σ : BiConfig n d => expectedFlexLoss σ.Adj μ ≤ ℓ)) :=
  ⟨S34.part_a p hp0 hp1, S34.part_b p hp0 hp1⟩
