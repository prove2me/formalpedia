-- Prove2me | solution 1 for SymQStab.Nine.exteriorHighMidCoeffLowBandSmallTop
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T13:14:23.542339+00:00
-- url     : https://prove2.me/submissions/33aa14c4-e1da-4e16-a6ad-7ef614ffcdfc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_61.hex_b7.Thm_SymQStab_Nine_lowBandSmallTopSectionPointwise
import Theorems.hex_74.hex_cd.Thm_SymQStab_Nine_levelOneCapSixthCoeff
import Theorems.hex_43.hex_b9.Thm_SymQStab_Nine_exteriorHighMidCoeffLowBandCore

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseKernel noiseOp F9)
open SymQStab.Structure (IsMonotone chi fc W1)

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

private lemma expect_noiseOp_mul {N : ℕ} (a b : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => noiseOp a f x * noiseOp b f x) =
      ∑ S : Finset (Fin N), a ^ S.card * b ^ S.card * fc f S ^ 2 := by
  have hpow : ∀ x, noiseOp a f x * noiseOp b f x =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * (chi S x * chi T x) := by
    intro x
    rw [noiseOp_walsh, noiseOp_walsh, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hpow]
  unfold expect
  have hlin : ∀ S T : Finset (Fin N),
      (∑ x, (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
        (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    intro S T
    rw [← Finset.mul_sum]
    unfold expect; ring
  have h1 : (∑ x, ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
      (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => hlin S T
  rw [h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [expect_chi_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma noiseOp_one {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp 1 f x = f x := by
  rw [noiseOp_walsh]
  simp only [one_pow, one_mul]
  exact (walsh_expansion f x).symm

private lemma expect_mono {N : ℕ} {f h : (Fin N → Bool) → ℝ} (hfh : ∀ x, f x ≤ h x) :
    expect f ≤ expect h := by
  unfold expect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hfh x) (by positivity)

private lemma expect_noiseOp_mul2 {N : ℕ} (a b : ℝ) (f h : (Fin N → Bool) → ℝ) :
    expect (fun x => noiseOp a f x * noiseOp b h x) =
      ∑ S : Finset (Fin N), a ^ S.card * b ^ S.card * (fc f S * fc h S) := by
  have hpow : ∀ x, noiseOp a f x * noiseOp b h x =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (a ^ S.card * fc f S) * (b ^ T.card * fc h T) * (chi S x * chi T x) := by
    intro x
    rw [noiseOp_walsh, noiseOp_walsh, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hpow]
  unfold expect
  have hlin : ∀ S T : Finset (Fin N),
      (∑ x, (a ^ S.card * fc f S) * (b ^ T.card * fc h T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
        (a ^ S.card * fc f S) * (b ^ T.card * fc h T) * expect (fun x => chi S x * chi T x) := by
    intro S T
    rw [← Finset.mul_sum]
    unfold expect; ring
  have h1 : (∑ x, ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
      (a ^ S.card * fc f S) * (b ^ T.card * fc h T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (a ^ S.card * fc f S) * (b ^ T.card * fc h T) * expect (fun x => chi S x * chi T x) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => hlin S T
  rw [h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [expect_chi_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma expect_mul_noiseOp {N : ℕ} (ρ : ℝ) (f h : (Fin N → Bool) → ℝ) :
    expect (fun x => f x * noiseOp ρ h x) =
      ∑ S : Finset (Fin N), ρ ^ S.card * (fc f S * fc h S) := by
  have := expect_noiseOp_mul2 1 ρ f h
  simp only [noiseOp_one, one_pow, one_mul] at this
  exact this

private def sg (b : Bool) : ℝ := if b then 1 else -1

@[simp] private lemma sg_true : sg true = 1 := rfl
@[simp] private lemma sg_false : sg false = -1 := rfl
@[simp] private lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]
private lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

private def flipAt {N : ℕ} (i : Fin N) (x : Fin N → Bool) : Fin N → Bool :=
  Function.update x i (!x i)

@[simp] private lemma flipAt_self {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    flipAt i x i = !x i := by simp [flipAt]

private lemma flipAt_ne {N : ℕ} {i j : Fin N} (h : j ≠ i) (x : Fin N → Bool) :
    flipAt i x j = x j := by simp [flipAt, Function.update_of_ne h]

private lemma flipAt_flipAt {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [flipAt_ne hj, flipAt_ne hj]

@[simp] private lemma update_flipAt {N : ℕ} (i : Fin N) (x : Fin N → Bool) (b : Bool) :
    Function.update (flipAt i x) i b = Function.update x i b := by
  simp [flipAt]

private def flipEquiv {N : ℕ} (i : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) :=
  ⟨flipAt i, flipAt i, flipAt_flipAt i, flipAt_flipAt i⟩

private lemma sum_flip {N : ℕ} (i : Fin N) (F : (Fin N → Bool) → ℝ) :
    ∑ x, F (flipAt i x) = ∑ x, F x :=
  Equiv.sum_comp (flipEquiv i) F

private lemma sum_sg_mul_eq_zero {N : ℕ} (i : Fin N) (h : (Fin N → Bool) → ℝ)
    (hh : ∀ y, h (flipAt i y) = h y) :
    ∑ x, sg (x i) * h x = 0 := by
  have e := sum_flip i (fun x => sg (x i) * h x)
  simp only [flipAt_self, sg_not, hh, neg_mul, Finset.sum_neg_distrib] at e
  linarith

/-! ## The noise kernel and one flipped coordinate -/

private lemma kernel_split {N : ℕ} (i : Fin N) (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ x y = (if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) *
      ∏ j ∈ Finset.univ.erase i, (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) :=
  (Finset.mul_prod_erase Finset.univ
    (fun j => if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) (Finset.mem_univ i)).symm

private lemma kernel_flip {N : ℕ} (i : Fin N) (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ x y - noiseKernel ρ x (flipAt i y) =
      ρ * sg (x i) * sg (y i) * (noiseKernel ρ x y + noiseKernel ρ x (flipAt i y)) := by
  have hprod : ∏ j ∈ Finset.univ.erase i,
      (if x j = flipAt i y j then (1 + ρ) / 2 else (1 - ρ) / 2) =
      ∏ j ∈ Finset.univ.erase i, (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [flipAt_ne (Finset.ne_of_mem_erase hj)]
  rw [kernel_split i ρ x y, kernel_split i ρ x (flipAt i y), hprod, flipAt_self]
  cases x i <;> cases y i <;> simp [sg] <;> ring

private lemma kernel_flip_both {N : ℕ} (i : Fin N) (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ (flipAt i x) (flipAt i y) = noiseKernel ρ x y := by
  unfold noiseKernel
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp
  · rw [flipAt_ne hj, flipAt_ne hj]

private lemma noiseOp_flip {N : ℕ} (i : Fin N) (ρ : ℝ) (h : (Fin N → Bool) → ℝ)
    (hh : ∀ y, h (flipAt i y) = h y) (x : Fin N → Bool) :
    noiseOp ρ h (flipAt i x) = noiseOp ρ h x := by
  unfold noiseOp
  rw [← sum_flip i (fun y => noiseKernel ρ (flipAt i x) y * h y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [kernel_flip_both, hh]

private lemma noiseOp_sg_mul {N : ℕ} (i : Fin N) (ρ : ℝ) (h : (Fin N → Bool) → ℝ)
    (hh : ∀ y, h (flipAt i y) = h y) (x : Fin N → Bool) :
    noiseOp ρ (fun y => sg (y i) * h y) x = ρ * sg (x i) * noiseOp ρ h x := by
  unfold noiseOp
  have hpt : ∀ y, noiseKernel ρ x y * (sg (y i) * h y) +
      noiseKernel ρ x (flipAt i y) * (sg (flipAt i y i) * h (flipAt i y)) =
      ρ * sg (x i) * (noiseKernel ρ x y * h y + noiseKernel ρ x (flipAt i y) * h (flipAt i y)) := by
    intro y
    have kf := kernel_flip i ρ x y
    rw [hh, flipAt_self, sg_not]
    linear_combination (sg (y i) * h y) * kf +
      (ρ * sg (x i) * h y * (noiseKernel ρ x y + noiseKernel ρ x (flipAt i y))) * sg_sq (y i)
  have e1 := sum_flip i (fun y => noiseKernel ρ x y * (sg (y i) * h y))
  have e2 := sum_flip i (fun y => noiseKernel ρ x y * h y)
  have hsum := Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) => hpt y)
  rw [Finset.sum_add_distrib, e1, ← Finset.mul_sum, Finset.sum_add_distrib, e2] at hsum
  linarith

private lemma kernel_symm {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ x y = noiseKernel ρ y x := by
  unfold noiseKernel
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : x j = y j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

private lemma expect_noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (noiseOp ρ f) = expect f := by
  unfold expect noiseOp
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ x, noiseKernel ρ x y = 1 := by
    simp_rw [kernel_symm ρ _ y]; exact sum_noiseKernel ρ y
  rw [this, one_mul]

private lemma noiseOp_nonneg {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (Fin N → Bool) → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : Fin N → Bool) : 0 ≤ noiseOp ρ f x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (noiseKernel_nonneg hρ x y) (hf y)

private lemma noiseOp_le_one {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (Fin N → Bool) → ℝ}
    (hf : ∀ y, f y ≤ 1) (x : Fin N → Bool) : noiseOp ρ f x ≤ 1 := by
  unfold noiseOp
  calc ∑ y, noiseKernel ρ x y * f y ≤ ∑ y, noiseKernel ρ x y * 1 :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y) (noiseKernel_nonneg hρ x y)
    _ = 1 := by simp [sum_noiseKernel]

private lemma noiseOp_add {N : ℕ} (ρ : ℝ) (f h : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ (fun y => f y + h y) x = noiseOp ρ f x + noiseOp ρ h x := by
  unfold noiseOp; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-! ## Expectation helpers -/

private lemma expect_add' {N : ℕ} (f h : (Fin N → Bool) → ℝ) :
    expect (fun x => f x + h x) = expect f + expect h := by
  unfold expect; rw [Finset.sum_add_distrib, add_div]

private lemma expect_cmul {N : ℕ} (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  unfold expect; rw [← Finset.mul_sum, mul_div_assoc]

private lemma expect_const {N : ℕ} (c : ℝ) : expect (fun _ : Fin N → Bool => c) = c := by
  unfold expect
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  push_cast; field_simp

private lemma fc_empty {N : ℕ} (f : (Fin N → Bool) → ℝ) : fc f ∅ = expect f := by
  unfold fc chi; simp
/-! ## The two sections of `g` along a coordinate -/

/-- `Ap x = 1` iff `g` equals `+1` on the lower point of the `i`-edge through `x`. -/
private noncomputable def Ap {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N)
    (x : Fin N → Bool) : ℝ :=
  if g (Function.update x i false) = 1 then 1 else 0

/-- `Am x = 1` iff `g` equals `-1` on the upper point of the `i`-edge through `x`. -/
private noncomputable def Am {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N)
    (x : Fin N → Bool) : ℝ :=
  if g (Function.update x i true) = -1 then 1 else 0

private lemma Ap_flip {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    Ap g i (flipAt i x) = Ap g i x := by simp [Ap]

private lemma Am_flip {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    Am g i (flipAt i x) = Am g i x := by simp [Am]

private lemma Ap_cases {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    Ap g i x = 0 ∨ Ap g i x = 1 := by unfold Ap; split_ifs <;> simp

private lemma Am_cases {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    Am g i x = 0 ∨ Am g i x = 1 := by unfold Am; split_ifs <;> simp

private lemma Ap_Am_le {N : ℕ} {g : (Fin N → Bool) → ℝ} (hmono : IsMonotone g) (i : Fin N)
    (x : Fin N → Bool) : Ap g i x + Am g i x ≤ 1 := by
  have hle : g (Function.update x i false) ≤ g (Function.update x i true) := by
    refine hmono _ _ fun j => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  unfold Ap Am
  split_ifs with h1 h2
  · rw [h1, h2] at hle; norm_num at hle
  all_goals norm_num

private lemma decomp {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbool : IsBoolean g) (i : Fin N)
    (x : Fin N → Bool) :
    g x = sg (x i) * (1 - Ap g i x - Am g i x) + Ap g i x - Am g i x := by
  cases hx : x i
  · have hu : Function.update x i false = x := by rw [← hx]; exact Function.update_eq_self i x
    have hA : Ap g i x = if g x = 1 then 1 else 0 := by simp [Ap, hu]
    rw [hA, sg_false]
    rcases hbool x with h | h
    · rw [if_pos h, h]; ring
    · rw [if_neg (by rw [h]; norm_num), h]; ring
  · have hu : Function.update x i true = x := by rw [← hx]; exact Function.update_eq_self i x
    have hB : Am g i x = if g x = -1 then 1 else 0 := by simp [Am, hu]
    rw [hB, sg_true]
    rcases hbool x with h | h
    · rw [if_neg (by rw [h]; norm_num), h]; ring
    · rw [if_pos h, h]; ring

private lemma noiseOp_decomp {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbool : IsBoolean g) (i : Fin N)
    (ρ : ℝ) (x : Fin N → Bool) :
    noiseOp ρ g x = ρ * sg (x i) * (1 - noiseOp ρ (Ap g i) x - noiseOp ρ (Am g i) x) +
      noiseOp ρ (Ap g i) x - noiseOp ρ (Am g i) x := by
  have hH : ∀ y, (fun y => 1 - Ap g i y - Am g i y) (flipAt i y) =
      (fun y => 1 - Ap g i y - Am g i y) y := fun y => by simp only [Ap_flip, Am_flip]
  have h1 : noiseOp ρ g x =
      noiseOp ρ (fun y => sg (y i) * (fun y => 1 - Ap g i y - Am g i y) y) x +
        noiseOp ρ (Ap g i) x - noiseOp ρ (Am g i) x := by
    unfold noiseOp
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [decomp hbool i y]; ring
  rw [h1, noiseOp_sg_mul i ρ _ hH]
  have h2 : noiseOp ρ (fun y => 1 - Ap g i y - Am g i y) x =
      1 - noiseOp ρ (Ap g i) x - noiseOp ρ (Am g i) x := by
    unfold noiseOp
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_noiseKernel]
  rw [h2]

/-! ## The quadratic form on each Walsh level -/

private lemma nonpos_of_mul_pos_right' {x ρ : ℝ} (h : x * ρ ≤ 0) (hρ : 0 < ρ) : x ≤ 0 := by
  by_contra hx
  have := mul_pos (lt_of_not_ge hx) hρ
  linarith

private lemma qform_nonpos {t ρ α γ U X a b : ℝ} (ht0 : 0 ≤ t) (htρ : t ≤ ρ) (hρ : 0 < ρ)
    (c1 : α + γ ≤ 0) (c2 : α - γ ≤ 0) (c3 : α + U * ρ + (γ + X * ρ / 2) ≤ 0)
    (c4 : α + U * ρ - (γ + X * ρ / 2) ≤ 0) :
    (α + U * t) * (a ^ 2 + b ^ 2) + (2 * γ + X * t) * (a * b) ≤ 0 := by
  have e : (α + U * t) * (a ^ 2 + b ^ 2) + (2 * γ + X * t) * (a * b) =
      (α + U * t + (γ + X * t / 2)) * (a + b) ^ 2 / 2 +
        (α + U * t - (γ + X * t / 2)) * (a - b) ^ 2 / 2 := by ring
  have n1 : α + U * t + (γ + X * t / 2) ≤ 0 := by
    apply nonpos_of_mul_pos_right' _ hρ
    have k : (α + U * t + (γ + X * t / 2)) * ρ =
        (α + γ) * (ρ - t) + (α + U * ρ + (γ + X * ρ / 2)) * t := by ring
    rw [k]
    have := mul_nonpos_of_nonpos_of_nonneg c1 (sub_nonneg.2 htρ)
    have := mul_nonpos_of_nonpos_of_nonneg c3 ht0
    linarith
  have n2 : α + U * t - (γ + X * t / 2) ≤ 0 := by
    apply nonpos_of_mul_pos_right' _ hρ
    have k : (α + U * t - (γ + X * t / 2)) * ρ =
        (α - γ) * (ρ - t) + (α + U * ρ - (γ + X * ρ / 2)) * t := by ring
    rw [k]
    have := mul_nonpos_of_nonpos_of_nonneg c2 (sub_nonneg.2 htρ)
    have := mul_nonpos_of_nonpos_of_nonneg c4 ht0
    linarith
  rw [e]
  have := mul_nonpos_of_nonpos_of_nonneg n1 (sq_nonneg (a + b))
  have := mul_nonpos_of_nonpos_of_nonneg n2 (sq_nonneg (a - b))
  linarith

/-- Two-section spectral bound: all nonconstant Walsh levels contribute nonpositively. -/
private lemma spectral2 {N : ℕ} (A B : (Fin N → Bool) → ℝ) {ρ α γ U X : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (c1 : α + γ ≤ 0) (c2 : α - γ ≤ 0) (c3 : α + U * ρ + (γ + X * ρ / 2) ≤ 0)
    (c4 : α + U * ρ - (γ + X * ρ / 2) ≤ 0) :
    α * (expect (fun x => A x * noiseOp ρ A x) + expect (fun x => B x * noiseOp ρ B x)) +
      γ * (expect (fun x => A x * noiseOp ρ B x) + expect (fun x => B x * noiseOp ρ A x)) +
      U * (expect (fun x => noiseOp ρ A x * noiseOp ρ A x) +
        expect (fun x => noiseOp ρ B x * noiseOp ρ B x)) +
      X * expect (fun x => noiseOp ρ A x * noiseOp ρ B x) ≤
    (α + U) * (expect A ^ 2 + expect B ^ 2) + (2 * γ + X) * (expect A * expect B) := by
  rw [expect_mul_noiseOp, expect_mul_noiseOp, expect_mul_noiseOp, expect_mul_noiseOp,
    expect_noiseOp_mul2, expect_noiseOp_mul2, expect_noiseOp_mul2]
  have hL : ∀ S : Finset (Fin N),
      α * (ρ ^ S.card * (fc A S * fc A S) + ρ ^ S.card * (fc B S * fc B S)) +
        γ * (ρ ^ S.card * (fc A S * fc B S) + ρ ^ S.card * (fc B S * fc A S)) +
        U * (ρ ^ S.card * ρ ^ S.card * (fc A S * fc A S) + ρ ^ S.card * ρ ^ S.card * (fc B S * fc B S)) +
        X * (ρ ^ S.card * ρ ^ S.card * (fc A S * fc B S)) =
      ρ ^ S.card * ((α + U * ρ ^ S.card) * (fc A S ^ 2 + fc B S ^ 2) +
        (2 * γ + X * ρ ^ S.card) * (fc A S * fc B S)) := fun S => by ring
  have hsum : α * (∑ S : Finset (Fin N), ρ ^ S.card * (fc A S * fc A S) +
        ∑ S : Finset (Fin N), ρ ^ S.card * (fc B S * fc B S)) +
      γ * (∑ S : Finset (Fin N), ρ ^ S.card * (fc A S * fc B S) +
        ∑ S : Finset (Fin N), ρ ^ S.card * (fc B S * fc A S)) +
      U * (∑ S : Finset (Fin N), ρ ^ S.card * ρ ^ S.card * (fc A S * fc A S) +
        ∑ S : Finset (Fin N), ρ ^ S.card * ρ ^ S.card * (fc B S * fc B S)) +
      X * ∑ S : Finset (Fin N), ρ ^ S.card * ρ ^ S.card * (fc A S * fc B S) =
      ∑ S : Finset (Fin N), ρ ^ S.card * ((α + U * ρ ^ S.card) * (fc A S ^ 2 + fc B S ^ 2) +
        (2 * γ + X * ρ ^ S.card) * (fc A S * fc B S)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => hL S
  rw [hsum, ← fc_empty A, ← fc_empty B]
  have h2 : (α + U) * (fc A ∅ ^ 2 + fc B ∅ ^ 2) + (2 * γ + X) * (fc A ∅ * fc B ∅) =
      ∑ S : Finset (Fin N), if S = ∅ then
        ρ ^ S.card * ((α + U * ρ ^ S.card) * (fc A S ^ 2 + fc B S ^ 2) +
          (2 * γ + X * ρ ^ S.card) * (fc A S * fc B S)) else 0 := by
    rw [Finset.sum_ite_eq']; simp
  rw [h2]
  refine Finset.sum_le_sum fun S _ => ?_
  split_ifs with hS
  · exact le_refl _
  · have hc : S.card ≠ 0 := fun h => hS (Finset.card_eq_zero.mp h)
    have hr : ρ ^ S.card ≤ ρ := pow_le_of_le_one hρ0.le hρ1 hc
    have hr0 : 0 ≤ ρ ^ S.card := pow_nonneg hρ0.le _
    exact mul_nonpos_of_nonneg_of_nonpos hr0 (qform_nonpos hr0 hr hρ0 c1 c2 c3 c4)

/-! ## The certificate constants -/

private noncomputable def mCp (s : ℝ) : ℝ := (314135 / 512 + 27323 / 128 * s + 19795 / 512 * s ^ 2)
private noncomputable def mL (s : ℝ) : ℝ := ((-326453 / 512) + (-52923 / 256) * s + (-14119 / 512) * s ^ 2)
private noncomputable def mal (s : ℝ) : ℝ := ((-1350033 / 1024) + (-188127 / 512) * s + (-64637 / 1024) * s ^ 2)
private noncomputable def mga (s : ℝ) : ℝ := (126437 / 512 + (-152299 / 1024) * s + (-49587 / 1024) * s ^ 2)
private noncomputable def mU (s : ℝ) : ℝ := (719927 / 512 + 80413 / 256 * s + 47405 / 1024 * s ^ 2)
private noncomputable def mX (s : ℝ) : ℝ := ((-539579 / 1024) + 89169 / 256 * s + 39949 / 512 * s ^ 2)

private noncomputable def Hr (r a b : ℝ) : ℝ :=
  (F9 (r * (1 - a - b) + (a - b)) + F9 (-(r * (1 - a - b)) + (a - b))) / 2 - F9 r

private lemma spec0p (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    mal s + mga s ≤ 0 := by
  simp only [mCp, mL, mal, mga, mU, mX]
  have ha : 0 ≤ s - 0 := by linarith [h0]
  have hb : 0 ≤ 1 - s := by linarith [h1]
  nlinarith [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 2), mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1), mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 0)]

private lemma spec0m (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    mal s - mga s ≤ 0 := by
  simp only [mCp, mL, mal, mga, mU, mX]
  have ha : 0 ≤ s - 0 := by linarith [h0]
  have hb : 0 ≤ 1 - s := by linarith [h1]
  nlinarith [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 2), mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1), mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 0)]

private lemma spec1p (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    mal s + mU s * (15 / 16 + 21 / 400 * s) + (mga s + mX s * (15 / 16 + 21 / 400 * s) / 2) ≤ 0 := by
  simp only [mCp, mL, mal, mga, mU, mX]
  rcases le_total s (1 / 4) with c0 | c0
  · have ha : 0 ≤ s - 0 := by linarith [h0]
    have hb : 0 ≤ 1 / 4 - s := by linarith [c0]
    nlinarith [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 3), mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2), mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1), mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 0)]
  · rcases le_total s (1 / 2) with c1 | c1
    · have ha : 0 ≤ s - 1 / 4 := by linarith [c0]
      have hb : 0 ≤ 1 / 2 - s := by linarith [c1]
      nlinarith [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 3), mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2), mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1), mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 0)]
    · have ha : 0 ≤ s - 1 / 2 := by linarith [c1]
      have hb : 0 ≤ 1 - s := by linarith [h1]
      nlinarith [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 3), mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2), mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1), mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 0)]

private lemma spec1m (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    mal s + mU s * (15 / 16 + 21 / 400 * s) - (mga s + mX s * (15 / 16 + 21 / 400 * s) / 2) ≤ 0 := by
  simp only [mCp, mL, mal, mga, mU, mX]
  have ha : 0 ≤ s - 0 := by linarith [h0]
  have hb : 0 ≤ 1 - s := by linarith [h1]
  nlinarith [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 3), mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2), mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1), mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 0)]

private lemma fin1 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    mCp s + mL s ≤ 0 := by
  simp only [mCp, mL, mal, mga, mU, mX]
  have ha : 0 ≤ s - 0 := by linarith [h0]
  have hb : 0 ≤ 1 - s := by linarith [h1]
  nlinarith [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 2), mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1), mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 0)]

private lemma fin2 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    2 * (mCp s + mL s) + (67 / 200 + 231 / 8000 * s) * (2 * mal s + 2 * mga s + 2 * mU s + mX s) < 0 := by
  simp only [mCp, mL, mal, mga, mU, mX]
  have ha : 0 ≤ s - 0 := by linarith [h0]
  have hb : 0 ≤ 1 - s := by linarith [h1]
  nlinarith [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 3), mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2), mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1), mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 0)]

/-! ## The section case -/

private theorem section_case {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hmono : IsMonotone g) (hndict : ¬ IsDictator g)
    (i : Fin N) (hβ : 33 / 100 - 11 / 10 * (ρ - 15 / 16) ≤ fc g {i}) (hlo : 15 / 16 < ρ)
    (hhi : ρ ≤ 99 / 100) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have hρabs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  set p := noiseOp ρ (Ap g i) with hp
  set q := noiseOp ρ (Am g i) with hq
  have hA0 : ∀ y, 0 ≤ Ap g i y := fun y => by rcases Ap_cases g i y with h | h <;> rw [h] <;> norm_num
  have hB0 : ∀ y, 0 ≤ Am g i y := fun y => by rcases Am_cases g i y with h | h <;> rw [h] <;> norm_num
  have hp0 : ∀ x, 0 ≤ p x := noiseOp_nonneg hρabs hA0
  have hq0 : ∀ x, 0 ≤ q x := noiseOp_nonneg hρabs hB0
  have hpq : ∀ x, p x + q x ≤ 1 := fun x => by
    rw [hp, hq, ← noiseOp_add]
    exact noiseOp_le_one hρabs (Ap_Am_le hmono i) x
  have hpf : ∀ x, p (flipAt i x) = p x := noiseOp_flip i ρ _ (Ap_flip g i)
  have hqf : ∀ x, q (flipAt i x) = q x := noiseOp_flip i ρ _ (Am_flip g i)
  -- the sizes of the two sections
  set δ := expect (Ap g i) with hδ
  have hZ : (0 : ℝ) < 2 ^ N := by positivity
  have hsumg : ∑ x, g x = ∑ x, sg (x i) * (1 - Ap g i x - Am g i x) +
      ∑ x, Ap g i x - ∑ x, Am g i x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [decomp hbool i x]
  have hz1 : ∑ x, sg (x i) * (1 - Ap g i x - Am g i x) = 0 :=
    sum_sg_mul_eq_zero i _ fun y => by simp only [Ap_flip, Am_flip]
  have hbal' : ∑ x, g x = 0 := hbal
  have hAB : ∑ x, Am g i x = ∑ x, Ap g i x := by linarith
  have hBδ : expect (Am g i) = δ := by rw [hδ]; unfold expect; rw [hAB]
  have hchi : ∀ x : Fin N → Bool, chi {i} x = sg (x i) := fun x => by
    unfold chi; rw [Finset.prod_singleton]; rfl
  have hsumgc : ∑ x, g x * chi {i} x = ∑ x, (1 - Ap g i x - Am g i x) +
      ∑ x, sg (x i) * Ap g i x - ∑ x, sg (x i) * Am g i x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hchi, decomp hbool i x]
    linear_combination (1 - Ap g i x - Am g i x) * sg_sq (x i)
  have hz2 : ∑ x, sg (x i) * Ap g i x = 0 := sum_sg_mul_eq_zero i _ (Ap_flip g i)
  have hz3 : ∑ x, sg (x i) * Am g i x = 0 := sum_sg_mul_eq_zero i _ (Am_flip g i)
  have hfc : fc g {i} = 1 - 2 * δ := by
    have h1 : fc g {i} = (∑ x, g x * chi {i} x) / 2 ^ N := rfl
    have h2 : ∑ x, (1 - Ap g i x - Am g i x) = 2 ^ N - ∑ x, Ap g i x - ∑ x, Am g i x := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [h1, hsumgc, hz2, hz3, h2, hAB, hδ]
    unfold expect
    field_simp
    ring
  have hδpos : 0 < δ := by
    by_contra hneg
    have hneg := not_lt.mp hneg
    have hsA : ∑ x, Ap g i x = 0 := by
      have h0 : 0 ≤ ∑ x, Ap g i x := Finset.sum_nonneg fun x _ => hA0 x
      have h1 : ∑ x, Ap g i x ≤ 0 := by
        have : δ = (∑ x, Ap g i x) / 2 ^ N := rfl
        rw [this, div_le_iff₀ hZ] at hneg; linarith
      linarith
    have hAz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hA0 x).mp hsA
    have hBz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hB0 x).mp (hAB.trans hsA)
    apply hndict
    refine ⟨i, Or.inl fun x => ?_⟩
    rw [decomp hbool i x, hAz x (Finset.mem_univ _), hBz x (Finset.mem_univ _)]
    simp [sg]
  -- pairing `x` with `flipAt i x`
  have hT : ∀ x, noiseOp ρ g x = ρ * sg (x i) * (1 - p x - q x) + p x - q x :=
    noiseOp_decomp hbool i ρ
  set Pair : (Fin N → Bool) → ℝ := fun x =>
    F9 (ρ * (1 - p x - q x) + (p x - q x)) + F9 (-(ρ * (1 - p x - q x)) + (p x - q x)) with hPair
  have hG : ∀ x, F9 (noiseOp ρ g x) + F9 (noiseOp ρ g (flipAt i x)) = Pair x := by
    intro x
    rw [hT x, hT (flipAt i x), hpf, hqf, flipAt_self, sg_not, hPair]
    cases x i <;> simp only [sg_true, sg_false] <;> ring_nf
  have hEpair : expect (fun x => F9 (noiseOp ρ g x)) = expect (fun x => Pair x / 2) := by
    unfold expect
    congr 1
    have e1 := sum_flip i (fun x => F9 (noiseOp ρ g x))
    have e2 : ∑ x, Pair x = ∑ x, F9 (noiseOp ρ g x) + ∑ x, F9 (noiseOp ρ g (flipAt i x)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => (hG x).symm
    rw [← Finset.sum_div, e2, e1]; ring
  -- the certificate constants at `s = (400 ρ - 375) / 21`
  set s := (400 * ρ - 375) / 21 with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  have hρs : ρ = 15 / 16 + 21 / 400 * s := by rw [hs]; ring
  have hδs : δ ≤ (67 / 200 + 231 / 8000 * s) := by rw [hs]; linarith
  have hcert : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
      Hr ρ a b ≤ mL s * (a + b) + mU s * (a ^ 2 + b ^ 2) + mX s * (a * b) ∧
      Hr ρ a b ≤ mCp s + (mL s + mal s) * a + (mL s + mga s) * b + mU s * (a ^ 2 + b ^ 2) +
        mX s * (a * b) ∧
      Hr ρ a b ≤ mCp s + (mL s + mga s) * a + (mL s + mal s) * b + mU s * (a ^ 2 + b ^ 2) +
        mX s * (a * b) :=
    fun a b ha hb hab => SymQStab.Nine.lowBandSmallTopSectionPointwise ρ a b hlo.le hhi ha hb hab
  have c1 : mal s + mga s ≤ 0 := spec0p s hs0 hs1
  have c2 : mal s - mga s ≤ 0 := spec0m s hs0 hs1
  have c3 : mal s + mU s * ρ + (mga s + mX s * ρ / 2) ≤ 0 := by
    rw [hρs]; exact spec1p s hs0 hs1
  have c4 : mal s + mU s * ρ - (mga s + mX s * ρ / 2) ≤ 0 := by
    rw [hρs]; exact spec1m s hs0 hs1
  have f1 : mCp s + mL s ≤ 0 := fin1 s hs0 hs1
  have f2 : 2 * (mCp s + mL s) + (67 / 200 + 231 / 8000 * s) * (2 * mal s + 2 * mga s + 2 * mU s + mX s) < 0 :=
    fin2 s hs0 hs1
  have hD : 0 < (67 / 200 + 231 / 8000 * s) := by linarith
  clear_value s
  generalize mCp s = C at hcert f1 f2
  generalize mL s = L at hcert f1 f2
  generalize mal s = α at hcert c1 c2 c3 c4 f2
  generalize mga s = γ at hcert c1 c2 c3 c4 f2
  generalize mU s = U at hcert c3 c4 f2
  generalize mX s = X at hcert c3 c4 f2
  -- pointwise majorant
  set RHS : (Fin N → Bool) → ℝ := fun x =>
    L * (p x + q x) + U * (p x ^ 2 + q x ^ 2) + X * (p x * q x) +
      Ap g i x * (C + α * p x + γ * q x) + Am g i x * (C + α * q x + γ * p x) with hRHS
  have hpt : ∀ x, Pair x / 2 ≤ F9 ρ + RHS x := by
    intro x
    obtain ⟨k0, kp, km⟩ := hcert (p x) (q x) (hp0 x) (hq0 x) (hpq x)
    have hPH : Pair x / 2 = Hr ρ (p x) (q x) + F9 ρ := by simp only [hPair, Hr]; ring
    have hAB1 := Ap_Am_le hmono i x
    rw [hPH]
    simp only [hRHS]
    rcases Ap_cases g i x with ha | ha <;> rcases Am_cases g i x with hb | hb <;>
      rw [ha, hb] <;> rw [ha, hb] at hAB1
    · linarith
    · linarith
    · linarith
    · norm_num at hAB1
  have hE1 : expect (fun x => F9 (noiseOp ρ g x)) ≤ F9 ρ + expect RHS := by
    rw [hEpair, ← expect_const (N := N) (F9 ρ), ← expect_add']
    exact expect_mono hpt
  -- expectation of the majorant
  have hRHS' : ∀ x, RHS x = L * p x + L * q x + U * (p x * p x) + U * (q x * q x) +
      X * (p x * q x) + C * Ap g i x + C * Am g i x + α * (Ap g i x * p x) +
      α * (Am g i x * q x) + γ * (Ap g i x * q x) + γ * (Am g i x * p x) := fun x => by
    simp only [hRHS]; ring
  have hErhs : expect RHS = L * expect p + L * expect q +
      U * expect (fun x => p x * p x) + U * expect (fun x => q x * q x) +
      X * expect (fun x => p x * q x) + C * expect (Ap g i) + C * expect (Am g i) +
      α * expect (fun x => Ap g i x * p x) + α * expect (fun x => Am g i x * q x) +
      γ * expect (fun x => Ap g i x * q x) + γ * expect (fun x => Am g i x * p x) := by
    unfold expect
    rw [Finset.sum_congr rfl (fun x _ => hRHS' x)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hEp : expect p = δ := by rw [hp, expect_noiseOp]
  have hEq : expect q = δ := by rw [hq, expect_noiseOp, hBδ]
  have hsp := spectral2 (Ap g i) (Am g i) hρ0 hρ1 c1 c2 c3 c4
  rw [← hp, ← hq, ← hδ, hBδ] at hsp
  -- the final inequality in `δ`
  have hlin : 2 * (L + C) + δ * (2 * α + 2 * γ + 2 * U + X) < 0 := by
    have k : (2 * (L + C) + δ * (2 * α + 2 * γ + 2 * U + X)) * (67 / 200 + 231 / 8000 * s) =
        ((67 / 200 + 231 / 8000 * s) - δ) * (2 * (L + C)) +
          δ * (2 * (C + L) + (67 / 200 + 231 / 8000 * s) * (2 * α + 2 * γ + 2 * U + X)) := by ring
    have t1 : ((67 / 200 + 231 / 8000 * s) - δ) * (2 * (L + C)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have t2 : δ * (2 * (C + L) + (67 / 200 + 231 / 8000 * s) * (2 * α + 2 * γ + 2 * U + X)) < 0 :=
      mul_neg_of_pos_of_neg hδpos f2
    have hm : (2 * (L + C) + δ * (2 * α + 2 * γ + 2 * U + X)) * (67 / 200 + 231 / 8000 * s) < 0 := by linarith
    by_contra hc
    exact absurd hm (not_lt.mpr (mul_nonneg (not_lt.mp hc) hD.le))
  have hfinal : δ * (2 * (L + C) + δ * (2 * α + 2 * γ + 2 * U + X)) < 0 :=
    mul_neg_of_pos_of_neg hδpos hlin
  have hneg : expect RHS < 0 := by
    rw [hErhs, hEp, hEq, hBδ]
    linarith [hsp, hfinal]
  linarith

/-! ## Level-one coefficients of monotone functions are nonnegative -/

private lemma fc_nonneg {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbool : IsBoolean g)
    (hmono : IsMonotone g) (i : Fin N) : 0 ≤ fc g {i} := by
  have hchi : ∀ x : Fin N → Bool, chi {i} x = sg (x i) := fun x => by
    unfold chi; rw [Finset.prod_singleton]; rfl
  have hsumgc : ∑ x, g x * chi {i} x = ∑ x, (1 - Ap g i x - Am g i x) +
      ∑ x, sg (x i) * Ap g i x - ∑ x, sg (x i) * Am g i x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hchi, decomp hbool i x]
    linear_combination (1 - Ap g i x - Am g i x) * sg_sq (x i)
  have hz2 : ∑ x, sg (x i) * Ap g i x = 0 := sum_sg_mul_eq_zero i _ (Ap_flip g i)
  have hz3 : ∑ x, sg (x i) * Am g i x = 0 := sum_sg_mul_eq_zero i _ (Am_flip g i)
  have h1 : fc g {i} = (∑ x, g x * chi {i} x) / 2 ^ N := rfl
  rw [h1, hsumgc, hz2, hz3]
  refine div_nonneg ?_ (by positivity)
  have : 0 ≤ ∑ x, (1 - Ap g i x - Am g i x) :=
    Finset.sum_nonneg fun x _ => by linarith [Ap_Am_le hmono i x]
  linarith

theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      2 / 3 < W1 g → W1 g ≤ 17 / 20 →
      (∀ i : Fin N, fc g {i} < 7 / 20) → (∃ i : Fin N, 1 / 10 < fc g {i}) →
      15 / 16 < ρ → ρ ≤ 99 / 100 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  intro N g ρ hbal hbool hmono hndict hW1 hW2 _hsmall _hex hlo hhi
  by_cases h : ∃ i : Fin N, 33 / 100 - 11 / 10 * (ρ - 15 / 16) ≤ fc g {i}
  · obtain ⟨i, hi⟩ := h
    exact section_case hbal hbool hmono hndict i hi hlo hhi
  · simp only [not_exists, not_le] at h
    by_cases h2 : ∃ i : Fin N, 1 / 6 < fc g {i}
    · exact SymQStab.Nine.exteriorHighMidCoeffLowBandCore N g ρ hbal hbool hmono hndict hW1 hW2 h h2 hlo hhi
    · simp only [not_exists, not_lt] at h2
      exfalso
      have hcap : ∀ i : Fin N, |fc g {i}| ≤ 1 / 6 := fun i =>
        abs_le.mpr ⟨by linarith [fc_nonneg hbool hmono i], h2 i⟩
      have := SymQStab.Nine.levelOneCapSixthCoeff N g hbool hcap
      linarith
