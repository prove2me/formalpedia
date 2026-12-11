-- Prove2me | solution 1 for SymQStab.Nine.intervalInterpolationMid
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:35:15.076494+00:00
-- url     : https://prove2.me/submissions/e661be3a-48a3-4ab5-ad9d-0b87585ffe1f

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp Sq)
open SymQStab.Structure (chi fc W1)

private lemma chi_mul {N : ℕ} (S T : Finset (Fin N)) (x : Fin N → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have h1 : ∀ U : Finset (Fin N), (∏ i ∈ U, if x i then (1 : ℝ) else -1) =
      ∏ i : Fin N, if i ∈ U then (if x i then 1 else -1) else 1 := by
    intro U
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
  rw [h1 S, h1 T, h1 (symmDiff S T), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [hs, ht, Finset.mem_symmDiff] <;> cases x i <;> norm_num

private lemma expect_chi {N : ℕ} (U : Finset (Fin N)) :
    expect (chi U) = if U = ∅ then 1 else 0 := by
  unfold expect chi
  have h1 : ∀ x : Fin N → Bool, (∏ i ∈ U, if x i then (1 : ℝ) else -1) =
      ∏ i : Fin N, if i ∈ U then (if x i then (1 : ℝ) else -1) else 1 := by
    intro x
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
  simp_rw [h1]
  have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    if i ∈ U then (if b then (1 : ℝ) else -1) else 1)).symm
  rw [hps]
  by_cases hU : U = ∅
  · subst hU
    simp only [Finset.notMem_empty, ↓reduceIte, Fintype.sum_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    norm_num
  · rw [if_neg hU]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    have hzero : (∏ j : Fin N, ∑ b : Bool, if j ∈ U then (if b then (1 : ℝ) else -1) else 1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi, Fintype.sum_bool]
    rw [hzero, zero_div]

private lemma expect_chi_mul {N : ℕ} (S T : Finset (Fin N)) :
    expect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have hsd : ∀ A B : Finset (Fin N), (symmDiff A B = ∅ ↔ A = B) := by
    intro A B
    simp only [Finset.ext_iff, Finset.mem_symmDiff, Finset.notMem_empty, iff_false, not_or,
      not_and, Classical.not_not]
    exact forall_congr' fun _ => by tauto
  simp_rw [chi_mul, expect_chi, hsd]

private lemma sum_chi_mul_chi {N : ℕ} (x y : Fin N → Bool) :
    ∑ S : Finset (Fin N), chi S x * chi S y = if x = y then (2 : ℝ) ^ N else 0 := by
  have h1 : ∀ S : Finset (Fin N), chi S x * chi S y =
      ∏ i ∈ S, (if x i = y i then (1 : ℝ) else -1) := by
    intro S; unfold chi; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> norm_num
  simp_rw [h1]
  have hpow : (Finset.univ : Finset (Fin N)).powerset = Finset.univ := by ext S; simp
  rw [← hpow, ← Finset.prod_one_add]
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
  · rw [if_neg hxy]
    have hne : ∃ i, x i ≠ y i := by by_contra h; push_neg at h; exact hxy (funext h)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma walsh_expansion {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    f x = ∑ S : Finset (Fin N), fc f S * chi S x := by
  unfold fc expect
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin N → Bool,
      (∑ S : Finset (Fin N), f y * chi S y * chi S x) =
        f y * (if x = y then (2 : ℝ) ^ N else 0) := by
    intro y
    have hmul : (∑ S : Finset (Fin N), f y * chi S y * chi S x) =
        f y * ∑ S : Finset (Fin N), chi S x * chi S y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hmul, sum_chi_mul_chi]
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp

private lemma noiseOp_chi {N : ℕ} (ρ : ℝ) (S : Finset (Fin N)) (x : Fin N → Bool) :
    noiseOp ρ (chi S) x = ρ ^ S.card * chi S x := by
  unfold noiseOp noiseKernel chi
  have h1 : ∀ y : Fin N → Bool,
      (∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) * (∏ i ∈ S, if y i then (1 : ℝ) else -1) =
      ∏ i : Fin N, (if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) *
        (if i ∈ S then (if y i then (1 : ℝ) else -1) else 1) := by
    intro y
    have hS : (∏ i ∈ S, if y i then (1 : ℝ) else -1) =
        ∏ i : Fin N, if i ∈ S then (if y i then (1 : ℝ) else -1) else 1 := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
    rw [hS, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
    (if i ∈ S then (if b then (1 : ℝ) else -1) else 1))).symm
  rw [hps]
  have hcoord : ∀ i : Fin N,
      (∑ b : Bool, (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
        (if i ∈ S then (if b then (1 : ℝ) else -1) else 1)) =
      if i ∈ S then ρ * (if x i then (1 : ℝ) else -1) else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> cases hx : x i <;> simp [hi, hx] <;> ring
  simp_rw [hcoord]
  rw [← Finset.prod_filter]
  have hfil : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by ext i; simp
  rw [hfil, Finset.prod_mul_distrib, Finset.prod_const]

private lemma noiseOp_walsh {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ f x = ∑ S : Finset (Fin N), ρ ^ S.card * fc f S * chi S x := by
  have hf : f = fun y => ∑ S : Finset (Fin N), fc f S * chi S y := funext (walsh_expansion f)
  conv_lhs => rw [hf]
  unfold noiseOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hS : (∑ y, noiseKernel ρ x y * (fc f S * chi S y)) = fc f S * noiseOp ρ (chi S) x := by
    unfold noiseOp; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hS, noiseOp_chi]
  ring

private lemma expect_sq_noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => (noiseOp ρ f x) ^ 2) =
      ∑ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 := by
  have hpow : ∀ x, (noiseOp ρ f x) ^ 2 =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x) := by
    intro x
    rw [noiseOp_walsh, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hpow]
  unfold expect
  have hlin : ∀ S T : Finset (Fin N),
      (∑ x, (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    intro S T
    rw [← Finset.mul_sum]
    unfold expect; ring
  have h1 : (∑ x, ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
      (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => hlin S T
  rw [h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [expect_chi_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma parseval_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ} (hbool : IsBoolean f) :
    ∑ S : Finset (Fin N), fc f S ^ 2 = 1 := by
  have h := expect_sq_noiseOp 1 f
  have hop1 : ∀ x, noiseOp 1 f x = f x := by
    intro x
    rw [noiseOp_walsh]
    simp only [one_pow, one_mul]
    exact (walsh_expansion f x).symm
  have hfsq : ∀ x, f x ^ 2 = 1 := fun x => by rcases hbool x with hx | hx <;> simp [hx]
  simp only [hop1, hfsq, one_pow, one_mul] at h
  have hexp1 : expect (fun _ : Fin N → Bool => (1 : ℝ)) = 1 := by
    unfold expect
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    push_cast; rw [div_self h2N]
  rw [hexp1] at h
  exact h.symm

private lemma dictator_of_W1_eq_one {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hbool : IsBoolean f) (hW1 : W1 f = 1) (hdeg1 : ∀ S : Finset (Fin N), S.card ≠ 1 → fc f S = 0) :
    IsDictator f := by
  have hf : ∀ x, f x = ∑ i : Fin N, fc f {i} * (if x i then 1 else -1) := by
    intro x
    rw [walsh_expansion f x]
    have hsum : ∑ S : Finset (Fin N), fc f S * chi S x =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = 1), fc f S * chi S x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin N) => S.card = 1)]
      have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), fc f S * chi S x = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        rw [hdeg1 S (Finset.mem_filter.mp hS).2, zero_mul]
      rw [h0, add_zero]
    rw [hsum]
    have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = 1), fc f S * chi S x =
        ∑ i : Fin N, fc f {i} * chi {i} x := by
      refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin N))) ?_ ?_ ?_ ?_ |>.symm
      · intro i _; simp
      · intro i _ j _ h; simpa using h
      · intro S hS
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
        exact ⟨i, Finset.mem_univ i, hi.symm⟩
      · intro i _; rfl
    rw [hbij]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold chi; simp
  have hcoeff : ∀ i : Fin N, fc f {i} = 1 ∨ fc f {i} = -1 ∨ fc f {i} = 0 := by
    intro i
    let x₀ : Fin N → Bool := fun _ => true
    let x₁ : Fin N → Bool := fun j => if j = i then false else true
    have hdiff : f x₀ - f x₁ = 2 * fc f {i} := by
      rw [hf x₀, hf x₁, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin N,
          fc f {j} * (if x₀ j then (1 : ℝ) else -1) - fc f {j} * (if x₁ j then (1 : ℝ) else -1) =
            if j = i then 2 * fc f {i} else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [x₀, x₁]; ring
        · simp [x₀, x₁, hji]
      simp_rw [hterm]; simp
    rcases hbool x₀ with h0 | h0 <;> rcases hbool x₁ with h1 | h1 <;> rw [h0, h1] at hdiff
    · right; right; linarith
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  have hex : ∃ i : Fin N, fc f {i} = 1 ∨ fc f {i} = -1 := by
    by_contra hno; push_neg at hno
    have h0 : ∀ i : Fin N, fc f {i} = 0 := fun i => by
      rcases hcoeff i with h | h | h
      · exact absurd h (hno i).1
      · exact absurd h (hno i).2
      · exact h
    unfold W1 at hW1
    simp [h0] at hW1
  obtain ⟨i, hi⟩ := hex
  have hother : ∀ j : Fin N, j ≠ i → fc f {j} = 0 := by
    intro j hji
    by_contra hj0
    have hi1 : fc f {i} ^ 2 = 1 := by rcases hi with h | h <;> simp [h]
    have hj1 : fc f {j} ^ 2 = 1 := by
      rcases hcoeff j with h | h | h
      · simp [h]
      · simp [h]
      · exact absurd h hj0
    have hge2 : (2 : ℝ) ≤ W1 f := by
      unfold W1
      have hle : fc f {i} ^ 2 + fc f {j} ^ 2 ≤ ∑ k : Fin N, fc f {k} ^ 2 := by
        have hsub : ({i, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg (fc f {k}))
        rw [Finset.sum_pair hji.symm] at hsum2
        exact hsum2
      linarith
    linarith
  refine ⟨i, ?_⟩
  rcases hi with hi1 | hi1
  · left; intro x; rw [hf x, Finset.sum_eq_single i]
    · simp [hi1]
    · intro j _ hji; simp [hother j hji]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  · right; intro x; rw [hf x, Finset.sum_eq_single i]
    · simp [hi1]
    · intro j _ hji; simp [hother j hji]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma expect_sq_noiseOp_lt {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hbool : IsBoolean f) (hndict : ¬ IsDictator f)
    (hpos : 0 < ρ) (hlt1 : ρ < 1) :
    expect (fun x => (noiseOp ρ f x) ^ 2) < ρ ^ 2 := by
  rw [expect_sq_noiseOp]
  have hfc0 : fc f ∅ = 0 := by
    unfold fc expect chi IsBalanced at *
    simp [hbal]
  have hle : ∀ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 ≤ ρ ^ 2 * fc f S ^ 2 := by
    intro S
    by_cases hS : S = ∅
    · subst hS; simp [hfc0]
    · have hcard : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      have hpow : ρ ^ (2 * S.card) ≤ ρ ^ 2 :=
        pow_le_pow_of_le_one hpos.le hlt1.le (by omega)
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have hsum_le : ∑ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 ≤ ρ ^ 2 := by
    calc ∑ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2
        ≤ ∑ S : Finset (Fin N), ρ ^ 2 * fc f S ^ 2 := Finset.sum_le_sum fun S _ => hle S
      _ = ρ ^ 2 * ∑ S : Finset (Fin N), fc f S ^ 2 := by rw [← Finset.mul_sum]
      _ = ρ ^ 2 := by rw [parseval_boolean hbool, mul_one]
  refine lt_of_le_of_ne hsum_le ?_
  intro heq
  have hterm : ∀ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 = ρ ^ 2 * fc f S ^ 2 := by
    have hdiff : ∑ S : Finset (Fin N), (ρ ^ 2 * fc f S ^ 2 - ρ ^ (2 * S.card) * fc f S ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, parseval_boolean hbool, mul_one, heq, sub_self]
    have hnonneg : ∀ S ∈ Finset.univ, 0 ≤ ρ ^ 2 * fc f S ^ 2 - ρ ^ (2 * S.card) * fc f S ^ 2 :=
      fun S _ => sub_nonneg.mpr (hle S)
    intro S
    have hzero := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hdiff S (Finset.mem_univ S)
    linarith
  have hdeg1 : ∀ S : Finset (Fin N), S.card ≠ 1 → fc f S = 0 := by
    intro S hS1
    by_cases hS0 : S = ∅
    · subst hS0; exact hfc0
    · have hcard : 2 ≤ S.card := by
        have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
        omega
      have hpow_lt : ρ ^ (2 * S.card) < ρ ^ 2 :=
        pow_lt_pow_right_of_lt_one₀ hpos hlt1 (by omega)
      have ht := hterm S
      have hmul : (ρ ^ 2 - ρ ^ (2 * S.card)) * fc f S ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · linarith
      · exact sq_eq_zero_iff.mp h2
  have hW1 : W1 f = 1 := by
    unfold W1
    have hsum1 : ∑ i : Fin N, fc f {i} ^ 2 =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = 1), fc f S ^ 2 := by
      refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin N))) ?_ ?_ ?_ ?_
      · intro i _; simp
      · intro i _ j _ h; simpa using h
      · intro S hS
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
        exact ⟨i, Finset.mem_univ i, hi.symm⟩
      · intro i _; rfl
    rw [hsum1, ← parseval_boolean hbool]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin N) => S.card = 1)]
    have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), fc f S ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      rw [hdeg1 S (Finset.mem_filter.mp hS).2, sq, mul_zero]
    rw [h0, add_zero]
  exact hndict (dictator_of_W1_eq_one hbool hW1 hdeg1)

private lemma noiseKernel_nonneg {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : Fin N → Bool) :
    0 ≤ noiseKernel ρ x y := by
  unfold noiseKernel
  refine Finset.prod_nonneg fun i _ => ?_
  have h1 : -1 ≤ ρ := (abs_le.mp hρ).1
  have h2 : ρ ≤ 1 := (abs_le.mp hρ).2
  split_ifs <;> linarith

private lemma sum_noiseKernel {N : ℕ} (ρ : ℝ) (x : Fin N → Bool) :
    ∑ y : Fin N → Bool, noiseKernel ρ x y = 1 := by
  unfold noiseKernel
  have h := Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2)
  rw [← h]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  cases x i <;> simp <;> ring

private lemma abs_noiseOp_le_one {N : ℕ} {ρ : ℝ} {g : (Fin N → Bool) → ℝ}
    (hρ : |ρ| ≤ 1) (hg : IsBoolean g) (x : Fin N → Bool) :
    |noiseOp ρ g x| ≤ 1 := by
  unfold noiseOp
  have hbdd : ∀ y, |g y| ≤ 1 := fun y => by rcases hg y with h | h <;> simp [h]
  calc |∑ y, noiseKernel ρ x y * g y|
      ≤ ∑ y, |noiseKernel ρ x y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, noiseKernel ρ x y * |g y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (noiseKernel_nonneg hρ x y)]
    _ ≤ ∑ y, noiseKernel ρ x y * 1 := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hbdd y) (noiseKernel_nonneg hρ x y)
    _ = 1 := by simp [sum_noiseKernel]

private lemma Sq_neg (q t : ℝ) : Sq q (-t) = Sq q t := by
  unfold Sq; ring

private lemma Sq_eq_sqrt_sq (q t : ℝ) : Sq q t = Sq q (Real.sqrt (t ^ 2)) := by
  rw [Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg ht, Sq_neg]

private lemma Sq_two (t : ℝ) : Sq 2 t = (1 + t ^ 2) / 2 := by
  unfold Sq
  norm_num [Real.rpow_two]
  ring

private lemma Sq_three (t : ℝ) : Sq 3 t = (1 + 3 * t ^ 2) / 4 := by
  unfold Sq
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h3, Real.rpow_natCast, Real.rpow_natCast]
  ring

private lemma rpow_concave_ineq {p A B : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hB : 0 < B) (hBA : B < A) :
    p * (A - B) * (A ^ (p - 1) + B ^ (p - 1)) ≤ 2 * (A ^ p - B ^ p) := by
  let F : ℝ → ℝ := fun x => 2 * (x ^ p - B ^ p) - p * (x - B) * (x ^ (p - 1) + B ^ (p - 1))
  have hF_deriv : ∀ x ∈ Set.Icc B A,
      HasDerivAt F (p * (x ^ (p - 1) - B ^ (p - 1) - (p - 1) * (x - B) * x ^ (p - 2))) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hB hx.1
    have h1 := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hxpos.ne')).sub_const (B ^ p)).const_mul 2
    have h2a : HasDerivAt (fun x => p * (x - B)) p x := by
      simpa using ((hasDerivAt_id x).sub_const B).const_mul p
    have h2b : HasDerivAt (fun x => x ^ (p - 1) + B ^ (p - 1)) ((p - 1) * x ^ (p - 1 - 1)) x :=
      (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hxpos.ne')).add_const (B ^ (p - 1))
    have h2 := h2a.mul h2b
    refine (h1.sub h2).congr_deriv ?_
    have hp_sub : p - 1 - 1 = p - 2 := by ring
    rw [hp_sub]
    ring
  have hF_nonneg : ∀ x ∈ Set.Icc B A,
      0 ≤ p * (x ^ (p - 1) - B ^ (p - 1) - (p - 1) * (x - B) * x ^ (p - 2)) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hBx
    · simp
    · have hmvt := exists_hasDerivAt_eq_slope (fun y => y ^ (p - 1))
        (fun y => (p - 1) * y ^ (p - 2)) hBx
        (fun y hy => (Real.continuousAt_rpow_const _ _ (Or.inl (lt_of_lt_of_le hB hy.1).ne')).continuousWithinAt)
        (fun y hy => by
          have hypos : 0 < y := lt_of_lt_of_le hB hy.1.le
          refine (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hypos.ne')).congr_deriv ?_
          have hp_sub : p - 1 - 1 = p - 2 := by ring
          rw [hp_sub])
      obtain ⟨c, hc, hslope⟩ := hmvt
      have hc_pos : 0 < c := lt_trans hB hc.1
      have hc_le : c ≤ x := hc.2.le
      have hpow_le : x ^ (p - 2) ≤ c ^ (p - 2) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc_le (by linarith)
      have hsub : 0 < x - B := sub_pos.mpr hBx
      have hslope_mul : x ^ (p - 1) - B ^ (p - 1) = (p - 1) * c ^ (p - 2) * (x - B) := by
        rw [eq_div_iff hsub.ne'] at hslope
        linarith
      have hdiff_ge : (p - 1) * (x - B) * x ^ (p - 2) ≤ x ^ (p - 1) - B ^ (p - 1) := by
        rw [hslope_mul]
        nlinarith [mul_le_mul_of_nonneg_left hpow_le (by linarith : 0 ≤ p - 1)]
      exact mul_nonneg (by linarith) (sub_nonneg.mpr hdiff_ge)
  have hmono : MonotoneOn F (Set.Icc B A) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc B A)
      (fun x hx => (hF_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hF_deriv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hF_nonneg x (interior_subset hx))
  have hFA : 0 ≤ F A := by
    have hFB : F B = 0 := by simp [F]
    rw [← hFB]
    exact hmono (Set.left_mem_Icc.mpr hBA.le) (Set.right_mem_Icc.mpr hBA.le) hBA.le
  dsimp [F] at hFA
  linarith

private lemma Sq_sqrt_concaveOn_and_strictMonoOn {q : ℝ} (hq2 : 2 < q) (hq3 : q < 3) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun u => Sq q (Real.sqrt u)) ∧
    StrictMonoOn (fun u => Sq q (Real.sqrt u)) (Set.Icc 0 1) := by
  let φ : ℝ → ℝ := fun u => Sq q (Real.sqrt u)
  let g : ℝ → ℝ := fun t =>
    (q / (4 * t)) * (((1 + t) / 2) ^ (q - 1) - ((1 - t) / 2) ^ (q - 1))
  let φ' : ℝ → ℝ := fun u => g (Real.sqrt u)
  have hcont : ContinuousOn φ (Set.Icc 0 1) := by
    have hsq : ContinuousOn Real.sqrt (Set.Icc (0 : ℝ) 1) := Real.continuous_sqrt.continuousOn
    have h1 : ContinuousOn (fun u => ((1 + Real.sqrt u) / 2) ^ q) (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const.add hsq).div_const 2).rpow_const (fun _ _ => Or.inr (by linarith))
    have h2 : ContinuousOn (fun u => ((1 - Real.sqrt u) / 2) ^ q) (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const.sub hsq).div_const 2).rpow_const (fun _ _ => Or.inr (by linarith))
    exact h1.add h2
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' u) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hu0.ne'
    have hpos1 : 0 < (1 + Real.sqrt u) / 2 := by
      have := Real.sqrt_nonneg u; linarith
    have hpos2 : 0 < (1 - Real.sqrt u) / 2 := by
      have : Real.sqrt u < 1 := (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) hu1)
      linarith
    have hd1 : HasDerivAt (fun t => ((1 + t) / 2) ^ q)
        ((q / 2) * ((1 + Real.sqrt u) / 2) ^ (q - 1)) (Real.sqrt u) := by
      have hlin : HasDerivAt (fun t => (1 + t) / 2) (1 / 2) (Real.sqrt u) := by
        simpa using ((hasDerivAt_id (Real.sqrt u)).const_add 1).div_const 2
      refine ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hpos1.ne')).comp (Real.sqrt u) hlin).congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun t => ((1 - t) / 2) ^ q)
        (-(q / 2) * ((1 - Real.sqrt u) / 2) ^ (q - 1)) (Real.sqrt u) := by
      have hlin : HasDerivAt (fun t => (1 - t) / 2) (-1 / 2) (Real.sqrt u) := by
        simpa using ((hasDerivAt_id (Real.sqrt u)).const_sub 1).div_const 2
      refine ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hpos2.ne')).comp (Real.sqrt u) hlin).congr_deriv ?_
      ring
    have hSq : HasDerivAt (Sq q)
        ((q / 2) * (((1 + Real.sqrt u) / 2) ^ (q - 1) - ((1 - Real.sqrt u) / 2) ^ (q - 1)))
        (Real.sqrt u) := by
      unfold Sq
      refine (hd1.add hd2).congr_deriv ?_
      ring
    refine (hSq.comp u hsq).congr_deriv ?_
    dsimp [φ', g]
    have hsq_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
    field_simp
    ring
  have hpos_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < φ' u := by
    intro u hu
    have ht0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
    have ht1 : Real.sqrt u < 1 := (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu.1.le hu.2)
    have hlt : (1 - Real.sqrt u) / 2 < (1 + Real.sqrt u) / 2 := by linarith
    have hrpow : ((1 - Real.sqrt u) / 2) ^ (q - 1) < ((1 + Real.sqrt u) / 2) ^ (q - 1) :=
      Real.rpow_lt_rpow (by linarith) hlt (by linarith)
    dsimp [φ', g]
    exact mul_pos (div_pos (by linarith) (by linarith)) (sub_pos.mpr hrpow)
  have hg_anti : AntitoneOn g (Set.Ioo 0 1) := by
    let g' : ℝ → ℝ := fun t =>
      (q / (4 * t ^ 2)) *
        (t * ((q - 1) / 2) * (((1 + t) / 2) ^ (q - 2) + ((1 - t) / 2) ^ (q - 2)) -
          (((1 + t) / 2) ^ (q - 1) - ((1 - t) / 2) ^ (q - 1)))
    have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have hposA : 0 < (1 + t) / 2 := by linarith
      have hposB : 0 < (1 - t) / 2 := by linarith
      have hq2' : q - 1 - 1 = q - 2 := by ring
      have hA : HasDerivAt (fun s => ((1 + s) / 2) ^ (q - 1))
          (((q - 1) / 2) * ((1 + t) / 2) ^ (q - 2)) t := by
        have hlin : HasDerivAt (fun s => (1 + s) / 2) (1 / 2) t := by
          simpa using ((hasDerivAt_id t).const_add 1).div_const 2
        refine ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hposA.ne')).comp t hlin).congr_deriv ?_
        rw [hq2']; ring
      have hB : HasDerivAt (fun s => ((1 - s) / 2) ^ (q - 1))
          (-((q - 1) / 2) * ((1 - t) / 2) ^ (q - 2)) t := by
        have hlin : HasDerivAt (fun s => (1 - s) / 2) (-1 / 2) t := by
          simpa using ((hasDerivAt_id t).const_sub 1).div_const 2
        refine ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hposB.ne')).comp t hlin).congr_deriv ?_
        rw [hq2']; ring
      have hnum := hA.sub hB
      have hquot : HasDerivAt (fun s => q / (4 * s)) (-q / (4 * t ^ 2)) t := by
        have h4s : HasDerivAt (fun s => 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul 4
        refine ((hasDerivAt_const t q).div h4s (by linarith)).congr_deriv ?_
        ring
      refine (hquot.mul hnum).congr_deriv ?_
      dsimp [g']
      field_simp
      ring
    have hg_nonpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g' t ≤ 0 := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have hineq := rpow_concave_ineq (p := q - 1) (A := (1 + t) / 2) (B := (1 - t) / 2)
        (by linarith) (by linarith) (by linarith) (by linarith)
      have hAB : (1 + t) / 2 - (1 - t) / 2 = t := by ring
      rw [hAB] at hineq
      have hq2' : q - 1 - 1 = q - 2 := by ring
      rw [hq2'] at hineq
      have hbrack : t * ((q - 1) / 2) * (((1 + t) / 2) ^ (q - 2) + ((1 - t) / 2) ^ (q - 2)) -
          (((1 + t) / 2) ^ (q - 1) - ((1 - t) / 2) ^ (q - 1)) ≤ 0 := by linarith
      dsimp [g']
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by positivity)) hbrack
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 1)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (by simpa [interior_Ioo] using ht)).hasDerivWithinAt)
      (fun t ht => hg_nonpos t (by simpa [interior_Ioo] using ht))
  have hφ'_anti : AntitoneOn φ' (Set.Ioo 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hu
    have hs1 : Real.sqrt u₁ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.mpr hu₁.1, (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu₁.1.le hu₁.2)⟩
    have hs2 : Real.sqrt u₂ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.mpr hu₂.1, (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu₂.1.le hu₂.2)⟩
    exact hg_anti hs1 hs2 (Real.sqrt_le_sqrt hu)
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) φ := by
    refine ⟨convex_Icc 0 1, fun u₁ hu₁ u₂ hu₂ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · rcases eq_or_lt_of_le ha with rfl | ha0
      · have hb1 : b = 1 := by linarith
        subst hb1; simp
      · rcases eq_or_lt_of_le hb with rfl | hb0
        · have ha1 : a = 1 := by linarith
          subst ha1; simp
        · let u := a * u₁ + b * u₂
          have hpos_diff : 0 < u₂ - u₁ := sub_pos.mpr hlt
          have hu1_diff : u - u₁ = b * (u₂ - u₁) := by dsimp [u]; linear_combination u₁ * hab
          have hu2_diff : u₂ - u = a * (u₂ - u₁) := by dsimp [u]; linear_combination -u₂ * hab
          have hu_gt : u₁ < u := by rw [← sub_pos, hu1_diff]; exact mul_pos hb0 hpos_diff
          have hu_lt : u < u₂ := by rw [← sub_pos, hu2_diff]; exact mul_pos ha0 hpos_diff
          have h1 : ∃ c₁ ∈ Set.Ioo u₁ u, φ' c₁ = (φ u - φ u₁) / (u - u₁) :=
            exists_hasDerivAt_eq_slope φ φ' hu_gt
              (hcont.mono (Set.Icc_subset_Icc hu₁.1 (le_trans hu_lt.le hu₂.2)))
              (fun x hx => hderiv x ⟨lt_of_le_of_lt hu₁.1 hx.1, lt_trans hx.2 (lt_of_lt_of_le hu_lt hu₂.2)⟩)
          have h2 : ∃ c₂ ∈ Set.Ioo u u₂, φ' c₂ = (φ u₂ - φ u) / (u₂ - u) :=
            exists_hasDerivAt_eq_slope φ φ' hu_lt
              (hcont.mono (Set.Icc_subset_Icc (le_trans hu₁.1 hu_gt.le) hu₂.2))
              (fun x hx => hderiv x ⟨lt_of_le_of_lt hu₁.1 (lt_trans hu_gt hx.1), lt_of_lt_of_le hx.2 hu₂.2⟩)
          obtain ⟨c₁, hc₁, hs1⟩ := h1
          obtain ⟨c₂, hc₂, hs2⟩ := h2
          have hc₁_mem : c₁ ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_lt hu₁.1 hc₁.1, lt_trans hc₁.2 (lt_of_lt_of_le hu_lt hu₂.2)⟩
          have hc₂_mem : c₂ ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_lt hu₁.1 (lt_trans hu_gt hc₂.1), lt_of_lt_of_le hc₂.2 hu₂.2⟩
          have hanti := hφ'_anti hc₁_mem hc₂_mem (le_of_lt (lt_trans hc₁.2 hc₂.1))
          rw [hs1, hs2] at hanti
          have hpos_diff : 0 < u₂ - u₁ := sub_pos.mpr hlt
          rw [hu1_diff, hu2_diff, div_le_div_iff₀ (mul_pos ha0 hpos_diff) (mul_pos hb0 hpos_diff)] at hanti
          have hcancel : (φ u₂ - φ u) * (b * (u₂ - u₁)) ≤ (φ u - φ u₁) * (a * (u₂ - u₁)) →
              a * φ u₁ + b * φ u₂ ≤ φ u := by
            intro h
            have h' : ((φ u₂ - φ u) * b) * (u₂ - u₁) ≤ ((φ u - φ u₁) * a) * (u₂ - u₁) := by linarith
            have h'' := le_of_mul_le_mul_right h' hpos_diff
            have hsum : a * φ u₁ + b * φ u₂ ≤ (a + b) * φ u := by linarith
            simpa [hab] using hsum
          exact hcancel hanti
    · simp only [← add_mul, hab, one_mul, le_refl]
    · rcases eq_or_lt_of_le ha with rfl | ha0
      · have hb1 : b = 1 := by linarith
        subst hb1; simp
      · rcases eq_or_lt_of_le hb with rfl | hb0
        · have ha1 : a = 1 := by linarith
          subst ha1; simp
        · let u := a * u₁ + b * u₂
          have hpos_diff : 0 < u₁ - u₂ := sub_pos.mpr hgt
          have hu2_diff : u - u₂ = a * (u₁ - u₂) := by dsimp [u]; linear_combination u₂ * hab
          have hu1_diff : u₁ - u = b * (u₁ - u₂) := by dsimp [u]; linear_combination -u₁ * hab
          have hu_gt : u₂ < u := by rw [← sub_pos, hu2_diff]; exact mul_pos ha0 hpos_diff
          have hu_lt : u < u₁ := by rw [← sub_pos, hu1_diff]; exact mul_pos hb0 hpos_diff
          have h1 : ∃ c₁ ∈ Set.Ioo u₂ u, φ' c₁ = (φ u - φ u₂) / (u - u₂) :=
            exists_hasDerivAt_eq_slope φ φ' hu_gt
              (hcont.mono (Set.Icc_subset_Icc hu₂.1 (le_trans hu_lt.le hu₁.2)))
              (fun x hx => hderiv x ⟨lt_of_le_of_lt hu₂.1 hx.1, lt_trans hx.2 (lt_of_lt_of_le hu_lt hu₁.2)⟩)
          have h2 : ∃ c₂ ∈ Set.Ioo u u₁, φ' c₂ = (φ u₁ - φ u) / (u₁ - u) :=
            exists_hasDerivAt_eq_slope φ φ' hu_lt
              (hcont.mono (Set.Icc_subset_Icc (le_trans hu₂.1 hu_gt.le) hu₁.2))
              (fun x hx => hderiv x ⟨lt_of_le_of_lt hu₂.1 (lt_trans hu_gt hx.1), lt_of_lt_of_le hx.2 hu₁.2⟩)
          obtain ⟨c₁, hc₁, hs1⟩ := h1
          obtain ⟨c₂, hc₂, hs2⟩ := h2
          have hc₁_mem : c₁ ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_lt hu₂.1 hc₁.1, lt_trans hc₁.2 (lt_of_lt_of_le hu_lt hu₁.2)⟩
          have hc₂_mem : c₂ ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_lt hu₂.1 (lt_trans hu_gt hc₂.1), lt_of_lt_of_le hc₂.2 hu₁.2⟩
          have hanti := hφ'_anti hc₁_mem hc₂_mem (le_of_lt (lt_trans hc₁.2 hc₂.1))
          rw [hs1, hs2] at hanti
          have hpos_diff : 0 < u₁ - u₂ := sub_pos.mpr hgt
          rw [hu2_diff, hu1_diff, div_le_div_iff₀ (mul_pos hb0 hpos_diff) (mul_pos ha0 hpos_diff)] at hanti
          have hcancel : (φ u₁ - φ u) * (a * (u₁ - u₂)) ≤ (φ u - φ u₂) * (b * (u₁ - u₂)) →
              a * φ u₁ + b * φ u₂ ≤ φ u := by
            intro h
            have h' : ((φ u₁ - φ u) * a) * (u₁ - u₂) ≤ ((φ u - φ u₂) * b) * (u₁ - u₂) := by linarith
            have h'' := le_of_mul_le_mul_right h' hpos_diff
            have hsum : a * φ u₁ + b * φ u₂ ≤ (a + b) * φ u := by linarith
            simpa [hab] using hsum
          exact hcancel hanti
  have hmono : StrictMonoOn φ (Set.Icc 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := φ') (convex_Icc 0 1) hcont
      (fun u hu => ?_) (fun u hu => ?_)
    · rw [interior_Icc] at hu
      exact (hderiv u hu).hasDerivWithinAt
    · rw [interior_Icc] at hu
      exact hpos_deriv u hu
  exact ⟨hconc, hmono⟩

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      ∀ q : ℝ, 2 ≤ q → q ≤ 3 → expect (fun x => Sq q (noiseOp ρ f x)) < Sq q ρ := by
  intro N f ρ hbal hbool hndict hpos hlt1 q hq2 hq3
  have hsq_lt : expect (fun x => (noiseOp ρ f x) ^ 2) < ρ ^ 2 :=
    expect_sq_noiseOp_lt hbal hbool hndict hpos hlt1
  rcases eq_or_lt_of_le hq2 with rfl | hq2_lt
  · simp_rw [Sq_two]
    unfold expect at hsq_lt ⊢
    have hsum : ∑ x : Fin N → Bool, (1 + noiseOp ρ f x ^ 2) / 2 =
        ((2 : ℝ) ^ N + ∑ x : Fin N → Bool, noiseOp ρ f x ^ 2) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; rfl
    rw [hsum]
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [div_lt_iff₀ h2N] at hsq_lt
    rw [div_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ N)]
    linarith
  · rcases eq_or_lt_of_le hq3 with rfl | hq3_lt
    · simp_rw [Sq_three]
      unfold expect at hsq_lt ⊢
      have hsum : ∑ x : Fin N → Bool, (1 + 3 * noiseOp ρ f x ^ 2) / 4 =
          ((2 : ℝ) ^ N + 3 * ∑ x : Fin N → Bool, noiseOp ρ f x ^ 2) / 4 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; rfl
      rw [hsum]
      have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      rw [div_lt_iff₀ h2N] at hsq_lt
      rw [div_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (2 : ℝ) ^ N)]
      linarith
    · obtain ⟨hconc, hmono⟩ := Sq_sqrt_concaveOn_and_strictMonoOn hq2_lt hq3_lt
      have hρ_abs : |ρ| ≤ 1 := by rw [abs_of_pos hpos]; exact hlt1.le
      have hmem : ∀ x : Fin N → Bool, (noiseOp ρ f x) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
        intro x
        have hx := abs_noiseOp_le_one hρ_abs hbool x
        exact ⟨sq_nonneg _, by nlinarith [abs_le.mp hx]⟩
      have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hw_nonneg : ∀ x ∈ (Finset.univ : Finset (Fin N → Bool)), 0 ≤ ((1 : ℝ) / 2 ^ N) :=
        fun _ _ => by positivity
      have hw_sum : ∑ _x ∈ (Finset.univ : Finset (Fin N → Bool)), ((1 : ℝ) / 2 ^ N) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; rw [mul_one_div, div_self h2N.ne']
      have hjensen := hconc.le_map_sum hw_nonneg hw_sum (fun x _ => hmem x)
      have hexp_eq : expect (fun x => Sq q (noiseOp ρ f x)) =
          ∑ x : Fin N → Bool, ((1 : ℝ) / 2 ^ N) • Sq q (Real.sqrt ((noiseOp ρ f x) ^ 2)) := by
        unfold expect
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_eq_mul, Sq_eq_sqrt_sq]
        ring
      have havg_eq : ∑ x : Fin N → Bool, ((1 : ℝ) / 2 ^ N) • (noiseOp ρ f x) ^ 2 =
          expect (fun x => (noiseOp ρ f x) ^ 2) := by
        unfold expect
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by rw [smul_eq_mul]; ring
      rw [hexp_eq]
      rw [havg_eq] at hjensen
      have havg_mem : expect (fun x => (noiseOp ρ f x) ^ 2) ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · unfold expect
          exact div_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) h2N.le
        · exact hsq_lt.le.trans (by nlinarith)
      have hρ2_mem : ρ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith⟩
      have hlt_rhs : Sq q (Real.sqrt (expect (fun x => (noiseOp ρ f x) ^ 2))) <
          Sq q (Real.sqrt (ρ ^ 2)) := hmono havg_mem hρ2_mem hsq_lt
      rw [Real.sqrt_sq hpos.le] at hlt_rhs
      exact lt_of_le_of_lt hjensen hlt_rhs
