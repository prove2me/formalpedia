-- Prove2me | solution 1 for SymQStab.Nine.intervalInterpolationTop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:13:09.76589+00:00
-- url     : https://prove2.me/submissions/06ab7459-5adb-4594-b5b8-f01cf618be6e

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


private lemma sinh_ge_self {s : ℝ} (hs : 0 ≤ s) : s ≤ Real.sinh s := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t => Real.sinh t - t) (Real.cosh x - 1) x := fun x =>
    (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
  have hnonneg : ∀ x : ℝ, 0 ≤ Real.cosh x - 1 := by
    intro x
    rw [Real.cosh_eq]
    have hexp : 0 < Real.exp x := Real.exp_pos x
    rw [Real.exp_neg]
    have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
    have : (Real.exp x + (Real.exp x)⁻¹) / 2 - 1 = (Real.exp x - 1) ^ 2 / (2 * Real.exp x) := by
      field_simp; ring
    rw [this]
    positivity
  have hmono : Monotone (fun t => Real.sinh t - t) :=
    monotone_of_deriv_nonneg (fun x => (hderiv x).differentiableAt) (fun x => by
      rw [(hderiv x).deriv]; exact hnonneg x)
  simpa using hmono hs

private lemma sinh_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < Real.sinh s := by
  linarith [sinh_ge_self hs.le]

private lemma sinh_cosh_ineq {p s : ℝ} (hp : 2 ≤ p) (hs : 0 < s) :
    2 * p * s * Real.cosh s < Real.sinh ((2 * p - 1) * s) + Real.sinh s := by
  let δ : ℝ → ℝ := fun t => Real.sinh ((2 * p - 1) * t) + Real.sinh t - 2 * p * t * Real.cosh t
  let δ' : ℝ → ℝ := fun t =>
    (2 * p - 1) * (Real.cosh ((2 * p - 1) * t) - Real.cosh t) - 2 * p * t * Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt δ (δ' t) t := by
    intro t
    have h1 : HasDerivAt (fun x => Real.sinh ((2 * p - 1) * x))
        (Real.cosh ((2 * p - 1) * t) * (2 * p - 1)) t := by
      have hlin : HasDerivAt (fun x => (2 * p - 1) * x) (2 * p - 1) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * p - 1)
      exact (Real.hasDerivAt_sinh ((2 * p - 1) * t)).comp t hlin
    have h2 : HasDerivAt Real.sinh (Real.cosh t) t := Real.hasDerivAt_sinh t
    have h3a : HasDerivAt (fun x => 2 * p * x) (2 * p) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * p)
    have h3 : HasDerivAt (fun x => 2 * p * x * Real.cosh x)
        (2 * p * Real.cosh t + 2 * p * t * Real.sinh t) t :=
      h3a.mul (Real.hasDerivAt_cosh t)
    exact ((h1.add h2).sub h3).congr_deriv (by dsimp [δ']; ring)
  have hpos_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < δ' t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hcosh_diff : Real.cosh ((2 * p - 1) * t) - Real.cosh t =
        2 * Real.sinh (p * t) * Real.sinh ((p - 1) * t) := by
      rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
      have ha : Real.exp ((2 * p - 1) * t) = Real.exp (p * t) * Real.exp ((p - 1) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hb : Real.exp (-((2 * p - 1) * t)) = Real.exp (-(p * t)) * Real.exp (-((p - 1) * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hc : Real.exp t = Real.exp (p * t) * Real.exp (-((p - 1) * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hd : Real.exp (-t) = Real.exp (-(p * t)) * Real.exp ((p - 1) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [ha, hb, hc, hd]; ring
    have hsinh_pt : 2 * Real.sinh t ≤ Real.sinh (p * t) := by
      have h2t : 2 * t ≤ p * t := by nlinarith
      have hsinh_mono : Monotone Real.sinh := by
        refine monotone_of_deriv_nonneg (fun x => (Real.hasDerivAt_sinh x).differentiableAt) ?_
        intro x; rw [(Real.hasDerivAt_sinh x).deriv]
        rw [Real.cosh_eq]; positivity
      have hle : Real.sinh (2 * t) ≤ Real.sinh (p * t) := hsinh_mono h2t
      have h2eq : Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t := by
        rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
        have h1 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
        rw [h1, h2]; ring
      have hcosh1 : 1 ≤ Real.cosh t := by
        rw [Real.cosh_eq]
        have hexp : 0 < Real.exp t := Real.exp_pos t
        rw [Real.exp_neg]
        have : (Real.exp t + (Real.exp t)⁻¹) / 2 - 1 = (Real.exp t - 1) ^ 2 / (2 * Real.exp t) := by
          field_simp; ring
        linarith [show 0 ≤ (Real.exp t - 1) ^ 2 / (2 * Real.exp t) by positivity]
      have hst_nonneg : 0 ≤ Real.sinh t := (sinh_pos_of_pos ht0).le
      nlinarith
    have hsinh_pm1 : t ≤ Real.sinh ((p - 1) * t) := by
      have h1 : t ≤ (p - 1) * t := by nlinarith
      have h2 : (p - 1) * t ≤ Real.sinh ((p - 1) * t) := sinh_ge_self (by nlinarith)
      linarith
    have hst_pos : 0 < Real.sinh t := sinh_pos_of_pos ht0
    have hbound : (2 * p - 1) * (2 * Real.sinh (p * t) * Real.sinh ((p - 1) * t)) ≥
        (2 * p - 1) * (2 * (2 * Real.sinh t) * t) := by
      have h2p1 : 0 < 2 * p - 1 := by linarith
      have h1 : 2 * (2 * Real.sinh t) * t ≤ 2 * Real.sinh (p * t) * Real.sinh ((p - 1) * t) := by
        nlinarith [mul_le_mul hsinh_pt hsinh_pm1 ht0.le (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 h2p1.le
    dsimp [δ']
    rw [hcosh_diff]
    have h6p : 2 * p * t * Real.sinh t < (2 * p - 1) * (2 * (2 * Real.sinh t) * t) := by
      have : (2 * p - 1) * (2 * (2 * Real.sinh t) * t) - 2 * p * t * Real.sinh t =
          (6 * p - 4) * (t * Real.sinh t) := by ring
      have h6 : 0 < 6 * p - 4 := by linarith
      have hts : 0 < t * Real.sinh t := mul_pos ht0 hst_pos
      linarith [mul_pos h6 hts]
    linarith
  have hstrict : StrictMonoOn δ (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := δ') (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t).hasDerivWithinAt)
      (fun t ht => by rw [interior_Ici] at ht; exact hpos_deriv t ht)
  have h0lt := hstrict (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hs.le) hs
  have hδ0 : δ 0 = 0 := by dsimp [δ]; simp
  rw [hδ0] at h0lt
  dsimp [δ] at h0lt
  linarith

private lemma F_ratio_lt {p s : ℝ} (hp2 : 2 ≤ p) (hp8 : p < 8) (hs : 0 < s) :
    p * Real.cosh ((p - 1) * s) / Real.sinh (p * s) < 8 * Real.cosh (7 * s) / Real.sinh (8 * s) := by
  let F : ℝ → ℝ := fun q => q * Real.cosh ((q - 1) * s) / Real.sinh (q * s)
  let F' : ℝ → ℝ := fun q =>
    (Real.cosh ((q - 1) * s) * Real.sinh (q * s) - q * s * Real.cosh s) / (Real.sinh (q * s)) ^ 2
  have hderiv : ∀ q ∈ Set.Icc (2 : ℝ) 8, HasDerivAt F (F' q) q := by
    intro q hq
    have hq_pos : 0 < q * s := mul_pos (by linarith [hq.1]) hs
    have hsinh_ne : Real.sinh (q * s) ≠ 0 := (sinh_pos_of_pos hq_pos).ne'
    have hlin1 : HasDerivAt (fun x => (x - 1) * s) s q := by
      simpa using ((hasDerivAt_id q).sub_const 1).mul_const s
    have hcosh : HasDerivAt (fun x => Real.cosh ((x - 1) * s)) (Real.sinh ((q - 1) * s) * s) q := by
      have h := (Real.hasDerivAt_cosh ((q - 1) * s)).comp q hlin1
      exact h
    have hnum : HasDerivAt (fun x => x * Real.cosh ((x - 1) * s))
        (1 * Real.cosh ((q - 1) * s) + q * (Real.sinh ((q - 1) * s) * s)) q :=
      (hasDerivAt_id q).mul hcosh
    have hlin2 : HasDerivAt (fun x => x * s) s q := by
      simpa using (hasDerivAt_id q).mul_const s
    have hden : HasDerivAt (fun x => Real.sinh (x * s)) (Real.cosh (q * s) * s) q := by
      have h := (Real.hasDerivAt_sinh (q * s)).comp q hlin2
      exact h
    have hdiv := hnum.div hden hsinh_ne
    refine hdiv.congr_deriv ?_
    have hsub : Real.cosh (q * s) * Real.cosh ((q - 1) * s) - Real.sinh (q * s) * Real.sinh ((q - 1) * s) =
        Real.cosh s := by
      rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
      have h1 : Real.exp (q * s) * Real.exp (-((q - 1) * s)) = Real.exp s := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(q * s)) * Real.exp ((q - 1) * s) = Real.exp (-s) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (h1 + h2) / 2
    dsimp [F']
    have hnum_eq : (1 * Real.cosh ((q - 1) * s) + q * (Real.sinh ((q - 1) * s) * s)) * Real.sinh (q * s) -
        q * Real.cosh ((q - 1) * s) * (Real.cosh (q * s) * s) =
        Real.cosh ((q - 1) * s) * Real.sinh (q * s) - q * s * Real.cosh s := by
      linear_combination -q * s * hsub
    rw [hnum_eq]
  have hpos_deriv : ∀ q ∈ Set.Ioo (2 : ℝ) 8, 0 < F' q := by
    intro q hq
    have hq_pos : 0 < q * s := mul_pos (by linarith [hq.1]) hs
    have hsinh_pos : 0 < Real.sinh (q * s) := sinh_pos_of_pos hq_pos
    have hineq := sinh_cosh_ineq hq.1.le hs
    have hid : 2 * (Real.cosh ((q - 1) * s) * Real.sinh (q * s)) =
        Real.sinh ((2 * q - 1) * s) + Real.sinh s := by
      rw [Real.cosh_eq, Real.sinh_eq, Real.sinh_eq, Real.sinh_eq]
      have h1 : Real.exp ((q - 1) * s) * Real.exp (q * s) = Real.exp ((2 * q - 1) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-((q - 1) * s)) * Real.exp (-(q * s)) = Real.exp (-((2 * q - 1) * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp ((q - 1) * s) * Real.exp (-(q * s)) = Real.exp (-s) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (-((q - 1) * s)) * Real.exp (q * s) = Real.exp s := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (h1 - h2 - h3 + h4) / 2
    have hnum_pos : 0 < Real.cosh ((q - 1) * s) * Real.sinh (q * s) - q * s * Real.cosh s := by
      linarith
    dsimp [F']
    exact div_pos hnum_pos (sq_pos_of_pos hsinh_pos)
  have hstrict : StrictMonoOn F (Set.Icc 2 8) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := F') (convex_Icc 2 8)
      (fun q hq => (hderiv q hq).continuousAt.continuousWithinAt)
      (fun q hq => by rw [interior_Icc] at hq; exact (hderiv q ⟨hq.1.le, hq.2.le⟩).hasDerivWithinAt)
      (fun q hq => by rw [interior_Icc] at hq; exact hpos_deriv q hq)
  have hlt := hstrict ⟨hp2, hp8.le⟩ ⟨by norm_num, le_refl 8⟩ hp8
  simpa [F, show (8 : ℝ) - 1 = 7 by norm_num] using hlt

private lemma rpow_ratio_antitoneOn {p : ℝ} (hp2 : 2 ≤ p) (hp8 : p < 8) :
    AntitoneOn (fun t : ℝ => (((1 + t) / 2) ^ p - ((1 - t) / 2) ^ p) /
      (((1 + t) / 2) ^ 8 - ((1 - t) / 2) ^ 8)) (Set.Ioo 0 1) := by
  let R : ℝ → ℝ := fun t => (((1 + t) / 2) ^ p - ((1 - t) / 2) ^ p) /
    (((1 + t) / 2) ^ 8 - ((1 - t) / 2) ^ 8)
  let R' : ℝ → ℝ := fun t =>
    ((p / 2 * (((1 + t) / 2) ^ (p - 1) + ((1 - t) / 2) ^ (p - 1))) *
        (((1 + t) / 2) ^ 8 - ((1 - t) / 2) ^ 8) -
      ((((1 + t) / 2) ^ p - ((1 - t) / 2) ^ p)) *
        (8 / 2 * (((1 + t) / 2) ^ 7 + ((1 - t) / 2) ^ 7))) /
      (((1 + t) / 2) ^ 8 - ((1 - t) / 2) ^ 8) ^ 2
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt R (R' t) t := by
    intro t ht
    have ha_pos : 0 < (1 + t) / 2 := by linarith [ht.1]
    have hb_pos : 0 < (1 - t) / 2 := by linarith [ht.2]
    have hba : (1 - t) / 2 < (1 + t) / 2 := by linarith [ht.1]
    have hden_pos : 0 < ((1 + t) / 2) ^ 8 - ((1 - t) / 2) ^ 8 :=
      sub_pos.mpr (pow_lt_pow_left₀ hba hb_pos.le (by norm_num))
    have ha_d : HasDerivAt (fun x => (1 + x) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_const t 1).add (hasDerivAt_id t)).div_const 2
    have hb_d : HasDerivAt (fun x => (1 - x) / 2) (-1 / 2) t := by
      simpa using ((hasDerivAt_const t 1).sub (hasDerivAt_id t)).div_const 2
    have hnum_p : HasDerivAt (fun x => ((1 + x) / 2) ^ p - ((1 - x) / 2) ^ p)
        (p / 2 * (((1 + t) / 2) ^ (p - 1) + ((1 - t) / 2) ^ (p - 1))) t := by
      have h1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ha_pos.ne')).comp t ha_d
      have h2 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hb_pos.ne')).comp t hb_d
      exact (h1.sub h2).congr_deriv (by ring)
    have hden_8 : HasDerivAt (fun x => ((1 + x) / 2) ^ 8 - ((1 - x) / 2) ^ 8)
        (8 / 2 * (((1 + t) / 2) ^ 7 + ((1 - t) / 2) ^ 7)) t := by
      have h1 := (ha_d.pow 8)
      have h2 := (hb_d.pow 8)
      exact (h1.sub h2).congr_deriv (by norm_num; ring)
    exact (hnum_p.div hden_8 hden_pos.ne').congr_deriv (by dsimp [R']; try ring)
  have hneg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, R' t < 0 := by
    intro t ht
    let a := (1 + t) / 2
    let b := (1 - t) / 2
    have ha_pos : 0 < a := by dsimp [a]; linarith [ht.1]
    have hb_pos : 0 < b := by dsimp [b]; linarith [ht.2]
    have hba : b < a := by dsimp [a, b]; linarith [ht.1]
    have hden_pos : 0 < a ^ 8 - b ^ 8 := sub_pos.mpr (pow_lt_pow_left₀ hba hb_pos.le (by norm_num))
    have hnum_p_pos : 0 < a ^ p - b ^ p :=
      sub_pos.mpr (Real.rpow_lt_rpow hb_pos.le hba (by linarith))
    let s : ℝ := -(Real.log (b / a)) / 2
    have hba_lt1 : b / a < 1 := (div_lt_one ha_pos).mpr hba
    have hba_pos : 0 < b / a := div_pos hb_pos ha_pos
    have hs_pos : 0 < s := by
      dsimp [s]
      have hlog : Real.log (b / a) < 0 := Real.log_neg hba_pos hba_lt1
      linarith
    have hexp_s : Real.exp (-2 * s) = b / a := by
      have h2s : -2 * s = Real.log (b / a) := by dsimp [s]; ring
      rw [h2s, Real.exp_log hba_pos]
    have hratio := F_ratio_lt hp2 hp8 hs_pos
    have hexp_rpow : ∀ q : ℝ, (b / a) ^ q = Real.exp (-2 * q * s) := by
      intro q
      rw [← hexp_s, ← Real.exp_mul]
      congr 1; ring
    have h_exp_id : ∀ (m : ℝ) (hm : 0 < m),
        (1 + Real.exp (-2 * (m - 1) * s)) / (1 - Real.exp (-2 * m * s)) =
          Real.exp s * Real.cosh ((m - 1) * s) / Real.sinh (m * s) := by
      intro m hm
      have hsinh_pos : 0 < Real.sinh (m * s) := sinh_pos_of_pos (mul_pos hm hs_pos)
      have hexp_lt1 : Real.exp (-2 * m * s) < 1 := by
        rw [Real.exp_lt_one_iff]; nlinarith
      have hden_ne : 1 - Real.exp (-2 * m * s) ≠ 0 := by linarith
      rw [div_eq_div_iff hden_ne hsinh_pos.ne']
      rw [Real.cosh_eq, Real.sinh_eq]
      have f1 : Real.exp s * Real.exp ((m - 1) * s) = Real.exp (m * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have f2 : Real.exp s * Real.exp (-((m - 1) * s)) = Real.exp ((2 - m) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have f4 : Real.exp (-2 * (m - 1) * s) * Real.exp (m * s) = Real.exp ((2 - m) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have f5 : Real.exp (-2 * (m - 1) * s) * Real.exp (-(m * s)) = Real.exp (-((3 * m - 2) * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      have f7 : Real.exp s * Real.exp (-((m - 1) * s)) * Real.exp (-2 * m * s) = Real.exp (-((3 * m - 2) * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have f8 : Real.exp s * Real.exp ((m - 1) * s) * Real.exp (-2 * m * s) = Real.exp (-(m * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hLHS_exp : (1 + Real.exp (-2 * (m - 1) * s)) * ((Real.exp (m * s) - Real.exp (-(m * s))) / 2) =
          (Real.exp (m * s) - Real.exp (-(m * s)) + Real.exp ((2 - m) * s) - Real.exp (-((3 * m - 2) * s))) / 2 := by
        linear_combination (f4 - f5) / 2
      have hRHS_exp : Real.exp s * ((Real.exp ((m - 1) * s) + Real.exp (-((m - 1) * s))) / 2) * (1 - Real.exp (-2 * m * s)) =
          (Real.exp (m * s) + Real.exp ((2 - m) * s) - Real.exp (-(m * s)) - Real.exp (-((3 * m - 2) * s))) / 2 := by
        linear_combination (f1 + f2 - f8 - f7) / 2
      rw [hLHS_exp, hRHS_exp]; ring
    have hLHS : p * (a ^ (p - 1) + b ^ (p - 1)) / (a ^ p - b ^ p) =
        (Real.exp s / a) * (p * Real.cosh ((p - 1) * s) / Real.sinh (p * s)) := by
      have h1 : a ^ (p - 1) + b ^ (p - 1) = a ^ (p - 1) * (1 + (b / a) ^ (p - 1)) := by
        rw [Real.div_rpow hb_pos.le ha_pos.le]
        have ha1 : a ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
        field_simp
      have h2 : a ^ p - b ^ p = a ^ p * (1 - (b / a) ^ p) := by
        rw [Real.div_rpow hb_pos.le ha_pos.le]
        have ha1 : a ^ p ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
        field_simp
      have h3 : a ^ p = a * a ^ (p - 1) := by
        rw [← Real.rpow_one_add' ha_pos.le (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]
        congr 1; ring
      rw [h1, h2, h3, hexp_rpow (p - 1), hexp_rpow p]
      have ha_p1 : a ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
      have hexp_eq := h_exp_id p (by linarith)
      calc p * (a ^ (p - 1) * (1 + Real.exp (-2 * (p - 1) * s))) / (a * a ^ (p - 1) * (1 - Real.exp (-2 * p * s)))
          = (p / a) * ((1 + Real.exp (-2 * (p - 1) * s)) / (1 - Real.exp (-2 * p * s))) := by
              field_simp
        _ = (p / a) * (Real.exp s * Real.cosh ((p - 1) * s) / Real.sinh (p * s)) := by rw [hexp_eq]
        _ = (Real.exp s / a) * (p * Real.cosh ((p - 1) * s) / Real.sinh (p * s)) := by ring
    have hRHS : 8 * (a ^ 7 + b ^ 7) / (a ^ 8 - b ^ 8) =
        (Real.exp s / a) * (8 * Real.cosh (7 * s) / Real.sinh (8 * s)) := by
      have h1 : a ^ 7 + b ^ 7 = a ^ 7 * (1 + (b / a) ^ 7) := by
        rw [mul_add, mul_one, ← mul_pow, mul_div_cancel₀ _ ha_pos.ne']
      have h2 : a ^ 8 - b ^ 8 = a ^ 8 * (1 - (b / a) ^ 8) := by
        rw [mul_sub, mul_one, ← mul_pow, mul_div_cancel₀ _ ha_pos.ne']
      have h3 : a ^ 8 = a * a ^ 7 := by ring
      have hexp7 : (b / a) ^ 7 = Real.exp (-2 * 7 * s) := by
        simpa [Real.rpow_natCast] using hexp_rpow 7
      have hexp8 : (b / a) ^ 8 = Real.exp (-2 * (8 : ℝ) * s) := by
        simpa [Real.rpow_natCast] using hexp_rpow 8
      rw [h1, h2, h3, hexp7, hexp8]
      have ha7 : a ^ 7 ≠ 0 := pow_ne_zero 7 ha_pos.ne'
      have hexp_eq := h_exp_id 8 (by norm_num)
      rw [show (8 : ℝ) - 1 = 7 by norm_num] at hexp_eq
      calc 8 * (a ^ 7 * (1 + Real.exp (-2 * 7 * s))) / (a * a ^ 7 * (1 - Real.exp (-2 * 8 * s)))
          = (8 / a) * ((1 + Real.exp (-2 * 7 * s)) / (1 - Real.exp (-2 * 8 * s))) := by
              field_simp
        _ = (8 / a) * (Real.exp s * Real.cosh (7 * s) / Real.sinh (8 * s)) := by rw [hexp_eq]
        _ = (Real.exp s / a) * (8 * Real.cosh (7 * s) / Real.sinh (8 * s)) := by ring
    have hlt_ratio : p * (a ^ (p - 1) + b ^ (p - 1)) / (a ^ p - b ^ p) <
        8 * (a ^ 7 + b ^ 7) / (a ^ 8 - b ^ 8) := by
      rw [hLHS, hRHS]
      exact mul_lt_mul_of_pos_left hratio (div_pos (Real.exp_pos s) ha_pos)
    have hcross : p * (a ^ (p - 1) + b ^ (p - 1)) * (a ^ 8 - b ^ 8) <
        (a ^ p - b ^ p) * (8 * (a ^ 7 + b ^ 7)) := by
      rw [div_lt_div_iff₀ hnum_p_pos hden_pos] at hlt_ratio; linarith
    dsimp [R']
    have hnum_neg : p / 2 * (a ^ (p - 1) + b ^ (p - 1)) * (a ^ 8 - b ^ 8) -
        (a ^ p - b ^ p) * (8 / 2 * (a ^ 7 + b ^ 7)) < 0 := by
      linarith
    exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hden_pos)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 1)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => by rw [interior_Ioo] at ht; exact (hderiv t ht).hasDerivWithinAt)
    (fun t ht => by rw [interior_Ioo] at ht; exact (hneg_deriv t ht).le)

private lemma Sq_abs (q t : ℝ) : Sq q |t| = Sq q t := by
  unfold Sq
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht]; ring

private lemma Sq_tangent_le {q ρ : ℝ} (hq3 : 3 < q) (hq9 : q < 9) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, Sq q t - Sq q ρ ≤ c * (Sq 9 t - Sq 9 ρ) := by
  let p := q - 1
  have hp2 : 2 < p := by dsimp [p]; linarith
  have hp8 : p < 8 := by dsimp [p]; linarith
  let R : ℝ → ℝ := fun t => (((1 + t) / 2) ^ p - ((1 - t) / 2) ^ p) /
    (((1 + t) / 2) ^ 8 - ((1 - t) / 2) ^ 8)
  have hR_anti : AntitoneOn R (Set.Ioo 0 1) := rpow_ratio_antitoneOn hp2.le hp8
  let c : ℝ := (q / 9) * R ρ
  have hc_pos : 0 < c := by
    dsimp [c, R]
    have ha : (1 - ρ) / 2 < (1 + ρ) / 2 := by linarith
    have hb : 0 ≤ (1 - ρ) / 2 := by linarith
    have hnum : 0 < ((1 + ρ) / 2) ^ p - ((1 - ρ) / 2) ^ p :=
      sub_pos.mpr (Real.rpow_lt_rpow hb ha (by linarith))
    have hden : 0 < ((1 + ρ) / 2) ^ 8 - ((1 - ρ) / 2) ^ 8 :=
      sub_pos.mpr (pow_lt_pow_left₀ ha hb (by norm_num))
    exact mul_pos (by positivity) (div_pos hnum hden)
  refine ⟨c, hc_pos, fun t ht => ?_⟩
  let h : ℝ → ℝ := fun x => Sq q x - Sq q ρ - c * (Sq 9 x - Sq 9 ρ)
  let Sq' : ℝ → ℝ → ℝ := fun m x =>
    m / 2 * (((1 + x) / 2) ^ (m - 1) - ((1 - x) / 2) ^ (m - 1))
  have hcont : ContinuousOn h (Set.Icc 0 1) := by
    have hcont_m : ∀ m : ℝ, 0 < m → ContinuousOn (fun x => Sq m x) (Set.Icc 0 1) := by
      intro m hm
      unfold Sq
      refine ContinuousOn.add ?_ ?_
      · exact (continuousOn_const.add continuousOn_id |>.div_const 2).rpow_const (fun x _ => Or.inr hm.le)
      · exact (continuousOn_const.sub continuousOn_id |>.div_const 2).rpow_const (fun x _ => Or.inr hm.le)
    exact ((hcont_m q (by linarith)).sub continuousOn_const).sub
      (continuousOn_const.mul ((hcont_m 9 (by norm_num)).sub continuousOn_const))
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (Sq' q x - c * Sq' 9 x) x := by
    intro x hx
    have ha_pos : 0 < (1 + x) / 2 := by linarith [hx.1]
    have hb_pos : 0 < (1 - x) / 2 := by linarith [hx.2]
    have ha_d : HasDerivAt (fun y => (1 + y) / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_const x 1).add (hasDerivAt_id x)).div_const 2
    have hb_d : HasDerivAt (fun y => (1 - y) / 2) (-1 / 2) x := by
      simpa using ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).div_const 2
    have hSq_d : ∀ m : ℝ, HasDerivAt (fun y => Sq m y) (Sq' m x) x := by
      intro m
      unfold Sq
      have h1 := (Real.hasDerivAt_rpow_const (p := m) (Or.inl ha_pos.ne')).comp x ha_d
      have h2 := (Real.hasDerivAt_rpow_const (p := m) (Or.inl hb_pos.ne')).comp x hb_d
      exact (h1.add h2).congr_deriv (by dsimp [Sq']; ring)
    exact ((hSq_d q).sub_const (Sq q ρ)).sub (((hSq_d 9).sub_const (Sq 9 ρ)).const_mul c)
  have hSq9_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < Sq' 9 x := by
    intro x hx
    dsimp [Sq']
    have ha : (1 - x) / 2 < (1 + x) / 2 := by linarith [hx.1]
    have hb : 0 ≤ (1 - x) / 2 := by linarith [hx.2]
    have hpow : ((1 - x) / 2) ^ (8 : ℕ) < ((1 + x) / 2) ^ (8 : ℕ) :=
      pow_lt_pow_left₀ ha hb (by norm_num)
    rw [show (9 : ℝ) - 1 = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    linarith
  have hratio_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Sq' q x = (q / 9) * R x * Sq' 9 x := by
    intro x hx
    dsimp [Sq', R, p]
    have ha : (1 - x) / 2 < (1 + x) / 2 := by linarith [hx.1]
    have hb : 0 ≤ (1 - x) / 2 := by linarith [hx.2]
    have hpow : ((1 - x) / 2) ^ (8 : ℕ) < ((1 + x) / 2) ^ (8 : ℕ) :=
      pow_lt_pow_left₀ ha hb (by norm_num)
    have hden_ne : ((1 + x) / 2) ^ 8 - ((1 - x) / 2) ^ 8 ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_pow_left₀ ha hb (by norm_num)).ne'
    rw [show (9 : ℝ) - 1 = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    have hdiv : ((((1 + x) / 2) ^ (q - 1) - ((1 - x) / 2) ^ (q - 1)) /
        (((1 + x) / 2) ^ 8 - ((1 - x) / 2) ^ 8)) *
        (((1 + x) / 2) ^ 8 - ((1 - x) / 2) ^ 8) =
        ((1 + x) / 2) ^ (q - 1) - ((1 - x) / 2) ^ (q - 1) := div_mul_cancel₀ _ hden_ne
    calc q / 2 * (((1 + x) / 2) ^ (q - 1) - ((1 - x) / 2) ^ (q - 1))
        = (q / 9) * (9 / 2 * (((((1 + x) / 2) ^ (q - 1) - ((1 - x) / 2) ^ (q - 1)) /
            (((1 + x) / 2) ^ 8 - ((1 - x) / 2) ^ 8)) *
            (((1 + x) / 2) ^ 8 - ((1 - x) / 2) ^ 8))) := by rw [hdiv]; ring
      _ = q / 9 * ((((1 + x) / 2) ^ (q - 1) - ((1 - x) / 2) ^ (q - 1)) /
            (((1 + x) / 2) ^ 8 - ((1 - x) / 2) ^ 8)) *
            (9 / 2 * (((1 + x) / 2) ^ 8 - ((1 - x) / 2) ^ 8)) := by ring
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρ0, hρ1⟩
  have hleft : ∀ x ∈ Set.Icc (0 : ℝ) ρ, h x ≤ h ρ := by
    have hmono : MonotoneOn h (Set.Icc 0 ρ) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ρ)
        (hcont.mono (Set.Icc_subset_Icc_right hρ1.le))
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hderiv x ⟨hx.1, lt_trans hx.2 hρ1⟩).hasDerivWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hρ1⟩
          rw [hratio_eq x hx_mem]
          have hanti := hR_anti hx_mem hρ_mem hx.2.le
          have hsq9 := hSq9_pos x hx_mem
          have hge : 0 ≤ ((q / 9) * R x - c) * Sq' 9 x := by
            refine mul_nonneg ?_ hsq9.le
            dsimp [c]
            have : (q / 9) * R ρ ≤ (q / 9) * R x :=
              mul_le_mul_of_nonneg_left hanti (by positivity)
            linarith
          linarith)
    exact fun x hx => hmono hx ⟨hρ0.le, le_refl ρ⟩ hx.2
  have hright : ∀ x ∈ Set.Icc ρ 1, h x ≤ h ρ := by
    have hanti : AntitoneOn h (Set.Icc ρ 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ρ 1)
        (hcont.mono (Set.Icc_subset_Icc_left hρ0.le))
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hderiv x ⟨lt_trans hρ0 hx.1, hx.2⟩).hasDerivWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hρ0 hx.1, hx.2⟩
          rw [hratio_eq x hx_mem]
          have hanti_R := hR_anti hρ_mem hx_mem hx.1.le
          have hsq9 := hSq9_pos x hx_mem
          have hle : ((q / 9) * R x - c) * Sq' 9 x ≤ 0 := by
            refine mul_nonpos_of_nonpos_of_nonneg ?_ hsq9.le
            dsimp [c]
            have : (q / 9) * R x ≤ (q / 9) * R ρ :=
              mul_le_mul_of_nonneg_left hanti_R (by positivity)
            linarith
          linarith)
    exact fun x hx => hanti ⟨le_refl ρ, hρ1.le⟩ hx hx.1
  have hhρ : h ρ = 0 := by dsimp [h]; ring
  rcases le_total t ρ with htρ | hρt
  · have hle := hleft t ⟨ht.1, htρ⟩
    rw [hhρ] at hle; dsimp [h] at hle; linarith
  · have hle := hright t ⟨hρt, ht.2⟩
    rw [hhρ] at hle; dsimp [h] at hle; linarith

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      (expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 ρ) →
      ∀ q : ℝ, 3 ≤ q → q ≤ 9 → expect (fun x => Sq q (noiseOp ρ f x)) < Sq q ρ := by
  intro N f ρ hbal hbool hndict hpos hlt1 h9 q hq3 hq9
  rcases eq_or_lt_of_le hq3 with rfl | hq3_lt
  · have hsq_lt : expect (fun x => (noiseOp ρ f x) ^ 2) < ρ ^ 2 :=
      expect_sq_noiseOp_lt hbal hbool hndict hpos hlt1
    simp_rw [Sq_three]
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
  · rcases eq_or_lt_of_le hq9 with rfl | hq9_lt
    · exact h9
    · obtain ⟨c, hc_pos, hc_le⟩ := Sq_tangent_le hq3_lt hq9_lt hpos hlt1
      have hρ_abs : |ρ| ≤ 1 := by rw [abs_of_pos hpos]; exact hlt1.le
      have hpt : ∀ x : Fin N → Bool,
          Sq q (noiseOp ρ f x) - Sq q ρ ≤ c * (Sq 9 (noiseOp ρ f x) - Sq 9 ρ) := by
        intro x
        have hx : |noiseOp ρ f x| ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨abs_nonneg _, abs_noiseOp_le_one hρ_abs hbool x⟩
        have hle := hc_le |noiseOp ρ f x| hx
        rwa [Sq_abs, Sq_abs] at hle
      have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hexp : expect (fun x => Sq q (noiseOp ρ f x)) - Sq q ρ ≤
          c * (expect (fun x => Sq 9 (noiseOp ρ f x)) - Sq 9 ρ) := by
        unfold expect
        have hsum_le : ∑ x : Fin N → Bool, (Sq q (noiseOp ρ f x) - Sq q ρ) ≤
            ∑ x : Fin N → Bool, c * (Sq 9 (noiseOp ρ f x) - Sq 9 ρ) :=
          Finset.sum_le_sum fun x _ => hpt x
        have hcard : (∑ _x : Fin N → Bool, (1 : ℝ)) = (2 : ℝ) ^ N := by
          simp [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        have hL : (∑ x : Fin N → Bool, (Sq q (noiseOp ρ f x) - Sq q ρ)) / (2 : ℝ) ^ N =
            (∑ x : Fin N → Bool, Sq q (noiseOp ρ f x)) / (2 : ℝ) ^ N - Sq q ρ := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, sub_div]
          push_cast; rw [mul_div_cancel_left₀ _ h2N.ne']
        have hR : (∑ x : Fin N → Bool, c * (Sq 9 (noiseOp ρ f x) - Sq 9 ρ)) / (2 : ℝ) ^ N =
            c * ((∑ x : Fin N → Bool, Sq 9 (noiseOp ρ f x)) / (2 : ℝ) ^ N - Sq 9 ρ) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rw [mul_div_assoc, sub_div, mul_div_cancel_left₀ _ h2N.ne']
        rw [← hL, ← hR]
        exact div_le_div_of_nonneg_right hsum_le h2N.le
      have hneg : c * (expect (fun x => Sq 9 (noiseOp ρ f x)) - Sq 9 ρ) < 0 :=
        mul_neg_of_pos_of_neg hc_pos (sub_neg.mpr h9)
      linarith
