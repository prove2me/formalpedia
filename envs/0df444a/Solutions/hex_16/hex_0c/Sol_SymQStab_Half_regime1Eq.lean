-- Prove2me | solution 1 for SymQStab.Half.regime1Eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:03:07.874707+00:00
-- url     : https://prove2.me/submissions/132a6fe8-98c0-44c7-b2fc-a446b07fca85

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBounded IsDictator noiseKernel noiseOp D deficit)
open SymQStab.Structure (chi fc W1 HalfOrderQuarterEquality)

/-! ## Walsh-Fourier basics and noise operator -/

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

private lemma noiseOp_comp {N : ℕ} (r₁ r₂ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp r₁ (noiseOp r₂ f) x = noiseOp (r₁ * r₂) f x := by
  have h1 : ∀ y, noiseOp r₂ f y = ∑ S : Finset (Fin N), r₂ ^ S.card * fc f S * chi S y :=
    noiseOp_walsh r₂ f
  change ∑ y, noiseKernel r₁ x y * noiseOp r₂ f y = noiseOp (r₁ * r₂) f x
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∑ S : Finset (Fin N), ∑ y : Fin N → Bool,
      noiseKernel r₁ x y * (r₂ ^ S.card * fc f S * chi S y) =
      ∑ S : Finset (Fin N), (r₁ * r₂) ^ S.card * fc f S * chi S x := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have hS : (∑ y, noiseKernel r₁ x y * (r₂ ^ S.card * fc f S * chi S y)) =
        r₂ ^ S.card * fc f S * noiseOp r₁ (chi S) x := by
      unfold noiseOp; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hS, noiseOp_chi, mul_pow]
    ring
  rw [h2, ← noiseOp_walsh]

private lemma expect_const {N : ℕ} (c : ℝ) : expect (fun _ : Fin N → Bool => c) = c := by
  unfold expect
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp

private lemma expect_add {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    expect (fun x => f x + g x) = expect f + expect g := by
  unfold expect; rw [Finset.sum_add_distrib, add_div]

private lemma expect_sub {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    expect (fun x => f x - g x) = expect f - expect g := by
  unfold expect; rw [Finset.sum_sub_distrib, sub_div]

private lemma expect_smul {N : ℕ} (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  unfold expect; rw [← Finset.mul_sum, mul_div_assoc]

private lemma expect_mono {N : ℕ} {f g : (Fin N → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    expect f ≤ expect g := by
  unfold expect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private lemma expect_nonneg {N : ℕ} {f : (Fin N → Bool) → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ expect f := by
  unfold expect
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

private lemma expect_congr {N : ℕ} {f g : (Fin N → Bool) → ℝ} (h : ∀ x, f x = g x) :
    expect f = expect g := by
  rw [show f = g from funext h]

private lemma expect_sum {N : ℕ} {κ : Type*} (s : Finset κ) (g : κ → (Fin N → Bool) → ℝ) :
    expect (fun x => ∑ k ∈ s, g k x) = ∑ k ∈ s, expect (g k) := by
  unfold expect; rw [Finset.sum_comm, Finset.sum_div]

private lemma plancherel {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    expect (fun x => f x * g x) = ∑ S : Finset (Fin N), fc f S * fc g S := by
  have h1 : ∀ x, f x * g x =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N), fc f S * fc g T * (chi S x * chi T x) := by
    intro x
    conv_lhs => rw [walsh_expansion f x, walsh_expansion g x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [h1, expect_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [expect_smul, expect_chi_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

private lemma fc_noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (S : Finset (Fin N)) :
    fc (noiseOp ρ f) S = ρ ^ S.card * fc f S := by
  unfold fc
  have h1 : ∀ x, noiseOp ρ f x * chi S x =
      ∑ T : Finset (Fin N), ρ ^ T.card * fc f T * (chi T x * chi S x) := by
    intro x
    rw [noiseOp_walsh, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp only [h1, expect_sum, expect_smul, expect_chi_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold fc; rfl

private lemma expect_sq_noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => (noiseOp ρ f x) ^ 2) =
      ∑ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 := by
  have h := plancherel (noiseOp ρ f) (noiseOp ρ f)
  simp_rw [← sq, fc_noiseOp, mul_pow, ← pow_mul, mul_comm _ 2] at h
  exact h

private lemma noiseOp_add {N : ℕ} (ρ : ℝ) (f g : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ (fun y => f y + g y) x = noiseOp ρ f x + noiseOp ρ g x := by
  unfold noiseOp
  simp_rw [mul_add, Finset.sum_add_distrib]

private lemma noiseOp_smul {N : ℕ} (ρ c : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ (fun y => c * f y) x = c * noiseOp ρ f x := by
  unfold noiseOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

private lemma noiseOp_neg_rho {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp (-ρ) f x = noiseOp ρ f (fun i => !x i) := by
  unfold noiseOp noiseKernel
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] <;> ring

private lemma expect_comp_not {N : ℕ} (F : (Fin N → Bool) → ℝ) :
    expect (fun x => F (fun i => !x i)) = expect F := by
  unfold expect
  congr 1
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  exact Equiv.sum_comp e F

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
    (hρ : |ρ| ≤ 1) (hg : IsBounded g) (x : Fin N → Bool) :
    |noiseOp ρ g x| ≤ 1 := by
  unfold noiseOp
  calc |∑ y, noiseKernel ρ x y * g y|
      ≤ ∑ y, |noiseKernel ρ x y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, noiseKernel ρ x y * |g y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (noiseKernel_nonneg hρ x y)]
    _ ≤ ∑ y, noiseKernel ρ x y * 1 := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hg y) (noiseKernel_nonneg hρ x y)
    _ = 1 := by simp [sum_noiseKernel]

/-! ## Coordinate decomposition and Bonami (2 → 4) and (2 → 6) -/

private def consEquiv (N : ℕ) : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by ext <;> simp
  right_inv x := Fin.cons_self_tail x

private lemma expect_succ {N : ℕ} (F : (Fin (N + 1) → Bool) → ℝ) :
    expect F = (expect (fun x' => F (Fin.cons true x')) + expect (fun x' => F (Fin.cons false x'))) / 2 := by
  unfold expect
  have hsum : ∑ x : Fin (N + 1) → Bool, F x =
      ∑ x' : Fin N → Bool, (F (Fin.cons true x') + F (Fin.cons false x')) := by
    rw [← Equiv.sum_comp (consEquiv N)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Fintype.sum_bool]
    rfl
  rw [hsum, Finset.sum_add_distrib, pow_succ]
  ring

private lemma noiseOp_cons {N : ℕ} (r : ℝ) (v : (Fin (N + 1) → Bool) → ℝ) (b : Bool) (x' : Fin N → Bool) :
    let v₀ : (Fin N → Bool) → ℝ := fun y' => (v (Fin.cons true y') + v (Fin.cons false y')) / 2
    let v₁ : (Fin N → Bool) → ℝ := fun y' => (v (Fin.cons true y') - v (Fin.cons false y')) / 2
    noiseOp r v (Fin.cons b x') = noiseOp r v₀ x' + (if b then r else -r) * noiseOp r v₁ x' := by
  intro v₀ v₁
  unfold noiseOp
  have hsum : ∑ y : Fin (N + 1) → Bool, noiseKernel r (Fin.cons b x') y * v y =
      ∑ y' : Fin N → Bool,
        (noiseKernel r (Fin.cons b x') (Fin.cons true y') * v (Fin.cons true y') +
         noiseKernel r (Fin.cons b x') (Fin.cons false y') * v (Fin.cons false y')) := by
    rw [← Equiv.sum_comp (consEquiv N)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Fintype.sum_bool]
    rfl
  have hker : ∀ (b' : Bool) (y' : Fin N → Bool),
      noiseKernel r (Fin.cons b x') (Fin.cons b' y') =
        (if b = b' then (1 + r) / 2 else (1 - r) / 2) * noiseKernel r x' y' := by
    intro b' y'
    unfold noiseKernel
    rw [Fin.prod_univ_succ]
    simp
  rw [hsum]
  simp_rw [hker]
  have hterm : ∀ y' : Fin N → Bool,
      ((if b = true then (1 + r) / 2 else (1 - r) / 2) * noiseKernel r x' y' * v (Fin.cons true y') +
       (if b = false then (1 + r) / 2 else (1 - r) / 2) * noiseKernel r x' y' * v (Fin.cons false y')) =
      noiseKernel r x' y' * v₀ y' + (if b then r else -r) * (noiseKernel r x' y' * v₁ y') := by
    intro y'
    dsimp [v₀, v₁]
    cases b <;> simp <;> ring
  rw [Finset.sum_congr rfl (fun y' _ => hterm y'), Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma expect_sq_cs {N : ℕ} (A B : (Fin N → Bool) → ℝ) :
    (expect (fun x => A x ^ 2 * B x ^ 2)) ^ 2 ≤
      expect (fun x => A x ^ 4) * expect (fun x => B x ^ 4) := by
  unfold expect
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool))
    (fun x => A x ^ 2) (fun x => B x ^ 2)
  have hA4 : ∑ x : Fin N → Bool, (A x ^ 2) ^ 2 = ∑ x : Fin N → Bool, A x ^ 4 :=
    Finset.sum_congr rfl fun x _ => by ring
  have hB4 : ∑ x : Fin N → Bool, (B x ^ 2) ^ 2 = ∑ x : Fin N → Bool, B x ^ 4 :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [hA4, hB4] at hcs
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (by positivity)

private lemma expect_pow_four_mul_sq {N : ℕ} (A B : (Fin N → Bool) → ℝ) :
    (expect (fun x => A x ^ 4 * B x ^ 2)) ^ 3 ≤
      (expect (fun x => A x ^ 6)) ^ 2 * expect (fun x => B x ^ 6) := by
  have hcs1 : (expect (fun x => A x ^ 4 * B x ^ 2)) ^ 2 ≤
      expect (fun x => A x ^ 6) * expect (fun x => A x ^ 2 * B x ^ 4) := by
    unfold expect
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool))
      (fun x => |A x| ^ 3) (fun x => |A x| * B x ^ 2)
    have e1 : ∑ x : Fin N → Bool, |A x| ^ 3 * (|A x| * B x ^ 2) =
        ∑ x : Fin N → Bool, A x ^ 4 * B x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      calc |A x| ^ 3 * (|A x| * B x ^ 2) = (|A x| ^ 2) ^ 2 * B x ^ 2 := by ring
        _ = (A x ^ 2) ^ 2 * B x ^ 2 := by rw [sq_abs]
        _ = A x ^ 4 * B x ^ 2 := by ring
    have e2 : ∑ x : Fin N → Bool, (|A x| ^ 3) ^ 2 = ∑ x : Fin N → Bool, A x ^ 6 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      calc (|A x| ^ 3) ^ 2 = (|A x| ^ 2) ^ 3 := by ring
        _ = (A x ^ 2) ^ 3 := by rw [sq_abs]
        _ = A x ^ 6 := by ring
    have e3 : ∑ x : Fin N → Bool, (|A x| * B x ^ 2) ^ 2 =
        ∑ x : Fin N → Bool, A x ^ 2 * B x ^ 4 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      calc (|A x| * B x ^ 2) ^ 2 = |A x| ^ 2 * B x ^ 4 := by ring
        _ = A x ^ 2 * B x ^ 4 := by rw [sq_abs]
    rw [e1, e2, e3] at hcs
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs (by positivity)
  have hcs2 : (expect (fun x => A x ^ 2 * B x ^ 4)) ^ 2 ≤
      expect (fun x => A x ^ 4 * B x ^ 2) * expect (fun x => B x ^ 6) := by
    unfold expect
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool))
      (fun x => A x ^ 2 * |B x|) (fun x => |B x| ^ 3)
    have e1 : ∑ x : Fin N → Bool, (A x ^ 2 * |B x|) * |B x| ^ 3 =
        ∑ x : Fin N → Bool, A x ^ 2 * B x ^ 4 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      calc (A x ^ 2 * |B x|) * |B x| ^ 3 = A x ^ 2 * (|B x| ^ 2) ^ 2 := by ring
        _ = A x ^ 2 * (B x ^ 2) ^ 2 := by rw [sq_abs]
        _ = A x ^ 2 * B x ^ 4 := by ring
    have e2 : ∑ x : Fin N → Bool, (A x ^ 2 * |B x|) ^ 2 =
        ∑ x : Fin N → Bool, A x ^ 4 * B x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      calc (A x ^ 2 * |B x|) ^ 2 = A x ^ 4 * |B x| ^ 2 := by ring
        _ = A x ^ 4 * B x ^ 2 := by rw [sq_abs]
    have e3 : ∑ x : Fin N → Bool, (|B x| ^ 3) ^ 2 = ∑ x : Fin N → Bool, B x ^ 6 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      calc (|B x| ^ 3) ^ 2 = (|B x| ^ 2) ^ 3 := by ring
        _ = (B x ^ 2) ^ 3 := by rw [sq_abs]
        _ = B x ^ 6 := by ring
    rw [e1, e2, e3] at hcs
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs (by positivity)
  have h42_nn : 0 ≤ expect (fun x => A x ^ 4 * B x ^ 2) :=
    expect_nonneg fun x => by positivity
  rcases h42_nn.eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by norm_num : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (expect_nonneg fun _ => Even.pow_nonneg ⟨3, rfl⟩ _)
  · have h4 : (expect (fun x => A x ^ 4 * B x ^ 2)) ^ 4 ≤
        (expect (fun x => A x ^ 6)) ^ 2 * (expect (fun x => A x ^ 4 * B x ^ 2) *
          expect (fun x => B x ^ 6)) := by
      calc (expect (fun x => A x ^ 4 * B x ^ 2)) ^ 4
          = ((expect (fun x => A x ^ 4 * B x ^ 2)) ^ 2) ^ 2 := by ring
        _ ≤ (expect (fun x => A x ^ 6) * expect (fun x => A x ^ 2 * B x ^ 4)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hcs1 2
        _ = (expect (fun x => A x ^ 6)) ^ 2 * (expect (fun x => A x ^ 2 * B x ^ 4)) ^ 2 := by ring
        _ ≤ (expect (fun x => A x ^ 6)) ^ 2 *
              (expect (fun x => A x ^ 4 * B x ^ 2) * expect (fun x => B x ^ 6)) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    have hmul : expect (fun x => A x ^ 4 * B x ^ 2) * (expect (fun x => A x ^ 4 * B x ^ 2)) ^ 3 ≤
        expect (fun x => A x ^ 4 * B x ^ 2) *
          ((expect (fun x => A x ^ 6)) ^ 2 * expect (fun x => B x ^ 6)) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul hpos

private lemma expect_pow_four_mul_sq_le {N : ℕ} (A B : (Fin N → Bool) → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : expect (fun x => A x ^ 6) ≤ a ^ 3) (hB : expect (fun x => B x ^ 6) ≤ b ^ 3) :
    expect (fun x => A x ^ 4 * B x ^ 2) ≤ a ^ 2 * b := by
  have hcs := expect_pow_four_mul_sq A B
  have h3 : (expect (fun x => A x ^ 4 * B x ^ 2)) ^ 3 ≤ (a ^ 2 * b) ^ 3 := by
    calc (expect (fun x => A x ^ 4 * B x ^ 2)) ^ 3
        ≤ (expect (fun x => A x ^ 6)) ^ 2 * expect (fun x => B x ^ 6) := hcs
      _ ≤ (a ^ 3) ^ 2 * b ^ 3 :=
          mul_le_mul (pow_le_pow_left₀ (expect_nonneg fun _ => by positivity) hA 2) hB
            (expect_nonneg fun _ => by positivity) (by positivity)
      _ = (a ^ 2 * b) ^ 3 := by ring
  have hnn : 0 ≤ expect (fun x => A x ^ 4 * B x ^ 2) := expect_nonneg fun _ => by positivity
  by_contra hlt
  push_neg at hlt
  have h1 : (a ^ 2 * b) ^ 2 ≤ (expect (fun x => A x ^ 4 * B x ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlt.le 2
  have hlt3 : (a ^ 2 * b) ^ 3 < (expect (fun x => A x ^ 4 * B x ^ 2)) ^ 3 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
  linarith

private lemma bonami_two_four :
    ∀ (N : ℕ) (r : ℝ), r ^ 2 ≤ 1 / 3 →
      ∀ (u : (Fin N → Bool) → ℝ),
        expect (fun x => (noiseOp r u x) ^ 4) ≤ (expect (fun x => u x ^ 2)) ^ 2 := by
  intro N
  induction N with
  | zero =>
    intro r _ u
    unfold expect noiseOp noiseKernel
    simp [Finset.univ_unique, Fin.default_eq_zero]; exact le_of_eq (by ring)
  | succ N ih =>
    intro r hr u
    let u₀ : (Fin N → Bool) → ℝ := fun y' => (u (Fin.cons true y') + u (Fin.cons false y')) / 2
    let u₁ : (Fin N → Bool) → ℝ := fun y' => (u (Fin.cons true y') - u (Fin.cons false y')) / 2
    let A : (Fin N → Bool) → ℝ := noiseOp r u₀
    let B : (Fin N → Bool) → ℝ := noiseOp r u₁
    have hL : expect (fun x => (noiseOp r u x) ^ 4) =
        expect (fun x' => A x' ^ 4) + 6 * r ^ 2 * expect (fun x' => A x' ^ 2 * B x' ^ 2) +
          r ^ 4 * expect (fun x' => B x' ^ 4) := by
      rw [expect_succ]
      simp_rw [noiseOp_cons r u]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hid : ∀ x', (A x' + r * B x') ^ 4 + (A x' + -r * B x') ^ 4 =
          2 * (A x' ^ 4 + 6 * r ^ 2 * (A x' ^ 2 * B x' ^ 2) + r ^ 4 * B x' ^ 4) := by
        intro x'; ring
      unfold expect at *
      rw [← add_div, ← Finset.sum_add_distrib]
      have hsum_eq : (∑ x', ((A x' + r * B x') ^ 4 + (A x' + -r * B x') ^ 4)) =
          ∑ x', 2 * (A x' ^ 4 + 6 * r ^ 2 * (A x' ^ 2 * B x' ^ 2) + r ^ 4 * B x' ^ 4) :=
        Finset.sum_congr rfl fun x' _ => hid x'
      rw [hsum_eq, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hR : expect (fun x => u x ^ 2) =
        expect (fun x' => u₀ x' ^ 2) + expect (fun x' => u₁ x' ^ 2) := by
      rw [expect_succ]
      have hid : ∀ x', u (Fin.cons true x') ^ 2 + u (Fin.cons false x') ^ 2 =
          2 * (u₀ x' ^ 2 + u₁ x' ^ 2) := by
        intro x'; dsimp [u₀, u₁]; ring
      unfold expect
      rw [← add_div, ← Finset.sum_add_distrib]
      simp_rw [hid, ← Finset.mul_sum, Finset.sum_add_distrib]
      ring
    have hcs := expect_sq_cs A B
    have hih0 : expect (fun x' => A x' ^ 4) ≤ (expect (fun x' => u₀ x' ^ 2)) ^ 2 := ih r hr u₀
    have hih1 : expect (fun x' => B x' ^ 4) ≤ (expect (fun x' => u₁ x' ^ 2)) ^ 2 := ih r hr u₁
    have hAB_nonneg : 0 ≤ expect (fun x' => A x' ^ 2 * B x' ^ 2) :=
      expect_nonneg fun x' => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hE0_nonneg : 0 ≤ expect (fun x' => u₀ x' ^ 2) := expect_nonneg fun x' => sq_nonneg _
    have hE1_nonneg : 0 ≤ expect (fun x' => u₁ x' ^ 2) := expect_nonneg fun x' => sq_nonneg _
    have hAB_le : expect (fun x' => A x' ^ 2 * B x' ^ 2) ≤
        expect (fun x' => u₀ x' ^ 2) * expect (fun x' => u₁ x' ^ 2) := by
      have hsq : (expect (fun x' => A x' ^ 2 * B x' ^ 2)) ^ 2 ≤
          (expect (fun x' => u₀ x' ^ 2) * expect (fun x' => u₁ x' ^ 2)) ^ 2 := by
        calc (expect (fun x' => A x' ^ 2 * B x' ^ 2)) ^ 2
            ≤ expect (fun x' => A x' ^ 4) * expect (fun x' => B x' ^ 4) := hcs
          _ ≤ (expect (fun x' => u₀ x' ^ 2)) ^ 2 * (expect (fun x' => u₁ x' ^ 2)) ^ 2 :=
              mul_le_mul hih0 hih1 (expect_nonneg fun x' => by positivity) (sq_nonneg _)
          _ = (expect (fun x' => u₀ x' ^ 2) * expect (fun x' => u₁ x' ^ 2)) ^ 2 := by ring
      exact le_of_sq_le_sq hsq (mul_nonneg hE0_nonneg hE1_nonneg)
    have hr6 : 6 * r ^ 2 ≤ 2 := by linarith
    have hr4 : r ^ 4 ≤ 1 := by
      have : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg r]
    have hB4_nonneg : 0 ≤ expect (fun x' => B x' ^ 4) := expect_nonneg fun x' => by positivity
    rw [hL, hR]
    calc expect (fun x' => A x' ^ 4) + 6 * r ^ 2 * expect (fun x' => A x' ^ 2 * B x' ^ 2) +
          r ^ 4 * expect (fun x' => B x' ^ 4)
        ≤ (expect (fun x' => u₀ x' ^ 2)) ^ 2 + 2 * (expect (fun x' => u₀ x' ^ 2) * expect (fun x' => u₁ x' ^ 2)) +
          1 * (expect (fun x' => u₁ x' ^ 2)) ^ 2 := by
            have h1 := mul_le_mul hr6 hAB_le hAB_nonneg (by norm_num)
            have h2 := mul_le_mul hr4 hih1 hB4_nonneg (by norm_num)
            linarith
      _ = (expect (fun x' => u₀ x' ^ 2) + expect (fun x' => u₁ x' ^ 2)) ^ 2 := by ring

private lemma bonami_two_six :
    ∀ (N : ℕ) (r : ℝ), r ^ 2 ≤ 1 / 5 →
      ∀ (u : (Fin N → Bool) → ℝ),
        expect (fun x => (noiseOp r u x) ^ 6) ≤ (expect (fun x => u x ^ 2)) ^ 3 := by
  intro N
  induction N with
  | zero =>
    intro r _ u
    unfold expect noiseOp noiseKernel
    simp [Finset.univ_unique, Fin.default_eq_zero]; exact le_of_eq (by ring)
  | succ N ih =>
    intro r hr u
    let u₀ : (Fin N → Bool) → ℝ := fun y' => (u (Fin.cons true y') + u (Fin.cons false y')) / 2
    let u₁ : (Fin N → Bool) → ℝ := fun y' => (u (Fin.cons true y') - u (Fin.cons false y')) / 2
    let A : (Fin N → Bool) → ℝ := noiseOp r u₀
    let B : (Fin N → Bool) → ℝ := noiseOp r u₁
    have hL : expect (fun x => (noiseOp r u x) ^ 6) =
        expect (fun x' => A x' ^ 6) + 15 * r ^ 2 * expect (fun x' => A x' ^ 4 * B x' ^ 2) +
          15 * r ^ 4 * expect (fun x' => A x' ^ 2 * B x' ^ 4) +
          r ^ 6 * expect (fun x' => B x' ^ 6) := by
      rw [expect_succ]
      simp_rw [noiseOp_cons r u]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hid : ∀ x', (A x' + r * B x') ^ 6 + (A x' + -r * B x') ^ 6 =
          2 * (A x' ^ 6 + 15 * r ^ 2 * (A x' ^ 4 * B x' ^ 2) +
            15 * r ^ 4 * (A x' ^ 2 * B x' ^ 4) + r ^ 6 * B x' ^ 6) := by
        intro x'; ring
      unfold expect at *
      rw [← add_div, ← Finset.sum_add_distrib]
      have hsum_eq : (∑ x', ((A x' + r * B x') ^ 6 + (A x' + -r * B x') ^ 6)) =
          ∑ x', 2 * (A x' ^ 6 + 15 * r ^ 2 * (A x' ^ 4 * B x' ^ 2) +
            15 * r ^ 4 * (A x' ^ 2 * B x' ^ 4) + r ^ 6 * B x' ^ 6) :=
        Finset.sum_congr rfl fun x' _ => hid x'
      rw [hsum_eq, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hR : expect (fun x => u x ^ 2) =
        expect (fun x' => u₀ x' ^ 2) + expect (fun x' => u₁ x' ^ 2) := by
      rw [expect_succ]
      have hid : ∀ x', u (Fin.cons true x') ^ 2 + u (Fin.cons false x') ^ 2 =
          2 * (u₀ x' ^ 2 + u₁ x' ^ 2) := by
        intro x'; dsimp [u₀, u₁]; ring
      unfold expect
      rw [← add_div, ← Finset.sum_add_distrib]
      simp_rw [hid, ← Finset.mul_sum, Finset.sum_add_distrib]
      ring
    have hih0 : expect (fun x' => A x' ^ 6) ≤ (expect (fun x' => u₀ x' ^ 2)) ^ 3 := ih r hr u₀
    have hih1 : expect (fun x' => B x' ^ 6) ≤ (expect (fun x' => u₁ x' ^ 2)) ^ 3 := ih r hr u₁
    have hE0_nn : 0 ≤ expect (fun x' => u₀ x' ^ 2) := expect_nonneg fun x' => sq_nonneg _
    have hE1_nn : 0 ≤ expect (fun x' => u₁ x' ^ 2) := expect_nonneg fun x' => sq_nonneg _
    have hA4B2 : expect (fun x' => A x' ^ 4 * B x' ^ 2) ≤
        expect (fun x' => u₀ x' ^ 2) ^ 2 * expect (fun x' => u₁ x' ^ 2) :=
      expect_pow_four_mul_sq_le A B hE0_nn hE1_nn hih0 hih1
    have hA2B4 : expect (fun x' => A x' ^ 2 * B x' ^ 4) ≤
        expect (fun x' => u₀ x' ^ 2) * expect (fun x' => u₁ x' ^ 2) ^ 2 := by
      have h := expect_pow_four_mul_sq_le B A hE1_nn hE0_nn hih1 hih0
      simpa only [mul_comm (B _ ^ 4) (A _ ^ 2), mul_comm (expect (fun x' => u₁ x' ^ 2) ^ 2)] using h
    have hr15_2 : 15 * r ^ 2 ≤ 3 := by linarith
    have hr15_4 : 15 * r ^ 4 ≤ 3 := by
      have : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg r]
    have hr6 : r ^ 6 ≤ 1 := by
      have : r ^ 6 = (r ^ 2) ^ 3 := by ring
      rw [this]; nlinarith [sq_nonneg r]
    have h42_nn : 0 ≤ expect (fun x' => A x' ^ 4 * B x' ^ 2) := expect_nonneg fun _ => by positivity
    have h24_nn : 0 ≤ expect (fun x' => A x' ^ 2 * B x' ^ 4) := expect_nonneg fun _ => by positivity
    have hB6_nn : 0 ≤ expect (fun x' => B x' ^ 6) := expect_nonneg fun _ => by positivity
    rw [hL, hR]
    have h1 := mul_le_mul hr15_2 hA4B2 h42_nn (by norm_num)
    have h2 := mul_le_mul hr15_4 hA2B4 h24_nn (by norm_num)
    have h3 := mul_le_mul hr6 hih1 hB6_nn (by norm_num)
    have h_expand : (expect (fun x' => u₀ x' ^ 2) + expect (fun x' => u₁ x' ^ 2)) ^ 3 =
        expect (fun x' => u₀ x' ^ 2) ^ 3 +
          3 * (expect (fun x' => u₀ x' ^ 2) ^ 2 * expect (fun x' => u₁ x' ^ 2)) +
          3 * (expect (fun x' => u₀ x' ^ 2) * expect (fun x' => u₁ x' ^ 2) ^ 2) +
          1 * expect (fun x' => u₁ x' ^ 2) ^ 3 := by ring
    linarith

private lemma hypercontractive_four_level {N : ℕ} {ρ : ℝ} (hρ : 3 * ρ ^ 2 ≤ 1)
    (d : ℕ) (h : (Fin N → Bool) → ℝ) (hd : ∀ S : Finset (Fin N), S.card < d → fc h S = 0) :
    expect (fun x => noiseOp ρ h x ^ 4) ≤
      (3 * ρ ^ 2) ^ (2 * d) * expect (fun x => h x ^ 2) ^ 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 3 / 3) ^ 2 ≤ 1 / 3 := by rw [div_pow, hs3]; norm_num
  have hτ : (Real.sqrt 3 * ρ) ^ 2 = 3 * ρ ^ 2 := by rw [mul_pow, hs3]
  have hστ : Real.sqrt 3 / 3 * (Real.sqrt 3 * ρ) = ρ := by
    rw [show Real.sqrt 3 / 3 * (Real.sqrt 3 * ρ) = Real.sqrt 3 ^ 2 / 3 * ρ by ring, hs3]; ring
  have hT : (fun x => noiseOp ρ h x ^ 4) =
      (fun x => noiseOp (Real.sqrt 3 / 3) (noiseOp (Real.sqrt 3 * ρ) h) x ^ 4) := by
    funext x; rw [noiseOp_comp, hστ]
  have h1 := bonami_two_four N (Real.sqrt 3 / 3) hσ (noiseOp (Real.sqrt 3 * ρ) h)
  have h2 : expect (fun x => noiseOp (Real.sqrt 3 * ρ) h x ^ 2) ≤
      (3 * ρ ^ 2) ^ d * expect (fun x => h x ^ 2) := by
    rw [expect_sq_noiseOp]
    have hE2 : expect (fun x => h x ^ 2) = ∑ S : Finset (Fin N), fc h S ^ 2 := by
      have := plancherel h h; simp only [sq] at this ⊢; exact this
    rw [hE2, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : S.card < d
    · rw [hd S hS]; simp
    · have hdS : d ≤ S.card := Nat.le_of_not_lt hS
      rw [show (Real.sqrt 3 * ρ) ^ (2 * S.card) = (3 * ρ ^ 2) ^ S.card by
        rw [pow_mul, hτ]]
      have hpow : (3 * ρ ^ 2) ^ S.card ≤ (3 * ρ ^ 2) ^ d :=
        pow_le_pow_of_le_one (by positivity) hρ hdS
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have h0 : 0 ≤ expect (fun x => noiseOp (Real.sqrt 3 * ρ) h x ^ 2) :=
    expect_nonneg fun _ => sq_nonneg _
  rw [hT]
  calc expect (fun x => noiseOp (Real.sqrt 3 / 3) (noiseOp (Real.sqrt 3 * ρ) h) x ^ 4)
      ≤ expect (fun x => noiseOp (Real.sqrt 3 * ρ) h x ^ 2) ^ 2 := h1
    _ ≤ ((3 * ρ ^ 2) ^ d * expect (fun x => h x ^ 2)) ^ 2 := pow_le_pow_left₀ h0 h2 2
    _ = (3 * ρ ^ 2) ^ (2 * d) * expect (fun x => h x ^ 2) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm d 2]

private lemma hypercontractive_six_level {N : ℕ} {ρ : ℝ} (hρ : 5 * ρ ^ 2 ≤ 1)
    (d : ℕ) (h : (Fin N → Bool) → ℝ) (hd : ∀ S : Finset (Fin N), S.card < d → fc h S = 0) :
    expect (fun x => noiseOp ρ h x ^ 6) ≤
      (5 * ρ ^ 2) ^ (3 * d) * expect (fun x => h x ^ 2) ^ 3 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 5 / 5) ^ 2 ≤ 1 / 5 := by rw [div_pow, hs5]; norm_num
  have hτ : (Real.sqrt 5 * ρ) ^ 2 = 5 * ρ ^ 2 := by rw [mul_pow, hs5]
  have hστ : Real.sqrt 5 / 5 * (Real.sqrt 5 * ρ) = ρ := by
    rw [show Real.sqrt 5 / 5 * (Real.sqrt 5 * ρ) = Real.sqrt 5 ^ 2 / 5 * ρ by ring, hs5]; ring
  have hT : (fun x => noiseOp ρ h x ^ 6) =
      (fun x => noiseOp (Real.sqrt 5 / 5) (noiseOp (Real.sqrt 5 * ρ) h) x ^ 6) := by
    funext x; rw [noiseOp_comp, hστ]
  have h1 := bonami_two_six N (Real.sqrt 5 / 5) hσ (noiseOp (Real.sqrt 5 * ρ) h)
  have h2 : expect (fun x => noiseOp (Real.sqrt 5 * ρ) h x ^ 2) ≤
      (5 * ρ ^ 2) ^ d * expect (fun x => h x ^ 2) := by
    rw [expect_sq_noiseOp]
    have hE2 : expect (fun x => h x ^ 2) = ∑ S : Finset (Fin N), fc h S ^ 2 := by
      have := plancherel h h; simp only [sq] at this ⊢; exact this
    rw [hE2, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : S.card < d
    · rw [hd S hS]; simp
    · have hdS : d ≤ S.card := Nat.le_of_not_lt hS
      rw [show (Real.sqrt 5 * ρ) ^ (2 * S.card) = (5 * ρ ^ 2) ^ S.card by
        rw [pow_mul, hτ]]
      have hpow : (5 * ρ ^ 2) ^ S.card ≤ (5 * ρ ^ 2) ^ d :=
        pow_le_pow_of_le_one (by positivity) hρ hdS
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have h0 : 0 ≤ expect (fun x => noiseOp (Real.sqrt 5 * ρ) h x ^ 2) :=
    expect_nonneg fun _ => sq_nonneg _
  rw [hT]
  calc expect (fun x => noiseOp (Real.sqrt 5 / 5) (noiseOp (Real.sqrt 5 * ρ) h) x ^ 6)
      ≤ expect (fun x => noiseOp (Real.sqrt 5 * ρ) h x ^ 2) ^ 3 := h1
    _ ≤ ((5 * ρ ^ 2) ^ d * expect (fun x => h x ^ 2)) ^ 3 := pow_le_pow_left₀ h0 h2 3
    _ = (5 * ρ ^ 2) ^ (3 * d) * expect (fun x => h x ^ 2) ^ 3 := by
        rw [mul_pow, ← pow_mul, mul_comm d 3]

/-! ## Rademacher sums and their moments -/

private def radSum {N : ℕ} (b : Fin N → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ i, b i * (if x i then 1 else -1)

private def pow_sum {N : ℕ} (b : Fin N → ℝ) (p : ℕ) : ℝ :=
  ∑ i, b i ^ p

private lemma radSum_cons {N : ℕ} (b : Fin (N + 1) → ℝ) (c : Bool) (x' : Fin N → Bool) :
    radSum b (Fin.cons c x') =
      radSum (fun i => b i.succ) x' + b 0 * (if c then 1 else -1) := by
  unfold radSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private lemma pow_sum_succ {N : ℕ} (b : Fin (N + 1) → ℝ) (p : ℕ) :
    pow_sum b p = b 0 ^ p + pow_sum (fun i => b i.succ) p := by
  unfold pow_sum
  rw [Fin.sum_univ_succ]

private lemma expect_radSum_pow_succ {N : ℕ} (b : Fin (N + 1) → ℝ) (k : ℕ) :
    expect (fun x => radSum b x ^ k) =
      expect (fun x' => ((radSum (fun i => b i.succ) x' + b 0) ^ k +
        (radSum (fun i => b i.succ) x' - b 0) ^ k) / 2) := by
  rw [expect_succ, ← expect_add]
  have hdiv : ∀ (F : (Fin N → Bool) → ℝ), expect F / 2 = expect (fun x' => F x' / 2) := fun F => by
    rw [show (fun x' => F x' / 2) = fun x' => (1 / 2 : ℝ) * F x' from funext fun _ => by ring,
      expect_smul]; ring
  rw [hdiv]
  refine expect_congr fun x' => ?_
  simp only [radSum_cons, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg,
    ← sub_eq_add_neg]

private lemma E_radSum_pow_two :
    ∀ (N : ℕ) (b : Fin N → ℝ), expect (fun x => radSum b x ^ 2) = pow_sum b 2 := by
  intro N
  induction N with
  | zero => intro b; unfold expect radSum pow_sum; simp
  | succ N ih =>
    intro b
    rw [expect_radSum_pow_succ, pow_sum_succ, ← ih (fun i => b i.succ)]
    generalize radSum (fun i => b i.succ) = z
    rw [show (fun x' => ((z x' + b 0) ^ 2 + (z x' - b 0) ^ 2) / 2) =
      (fun x' => z x' ^ 2 + b 0 ^ 2) from funext fun x' => by ring, expect_add, expect_const]
    ring

private lemma E_radSum_pow_four :
    ∀ (N : ℕ) (b : Fin N → ℝ),
      expect (fun x => radSum b x ^ 4) = 3 * pow_sum b 2 ^ 2 - 2 * pow_sum b 4 := by
  intro N
  induction N with
  | zero => intro b; unfold expect radSum pow_sum; simp
  | succ N ih =>
    intro b
    have h2 := E_radSum_pow_two N (fun i => b i.succ)
    rw [expect_radSum_pow_succ, pow_sum_succ, pow_sum_succ]
    generalize hzd : radSum (fun i => b i.succ) = z at h2 ⊢
    have ih' : expect (fun x => z x ^ 4) =
        3 * pow_sum (fun i => b i.succ) 2 ^ 2 - 2 * pow_sum (fun i => b i.succ) 4 := by
      rw [← hzd]; exact ih (fun i => b i.succ)
    rw [show (fun x' => ((z x' + b 0) ^ 4 + (z x' - b 0) ^ 4) / 2) =
      (fun x' => z x' ^ 4 + 6 * b 0 ^ 2 * z x' ^ 2 + b 0 ^ 4) from funext fun x' => by ring]
    simp only [expect_add, expect_smul, expect_const, ih', h2]
    ring

private lemma E_radSum_pow_six :
    ∀ (N : ℕ) (b : Fin N → ℝ),
      expect (fun x => radSum b x ^ 6) =
        15 * pow_sum b 2 ^ 3 - 30 * pow_sum b 2 * pow_sum b 4 + 16 * pow_sum b 6 := by
  intro N
  induction N with
  | zero => intro b; unfold expect radSum pow_sum; simp
  | succ N ih =>
    intro b
    have h2 := E_radSum_pow_two N (fun i => b i.succ)
    have h4 := E_radSum_pow_four N (fun i => b i.succ)
    rw [expect_radSum_pow_succ, pow_sum_succ, pow_sum_succ, pow_sum_succ]
    generalize hzd : radSum (fun i => b i.succ) = z at h2 h4 ⊢
    have ih' : expect (fun x => z x ^ 6) =
        15 * pow_sum (fun i => b i.succ) 2 ^ 3 -
          30 * pow_sum (fun i => b i.succ) 2 * pow_sum (fun i => b i.succ) 4 +
          16 * pow_sum (fun i => b i.succ) 6 := by
      rw [← hzd]; exact ih (fun i => b i.succ)
    rw [show (fun x' => ((z x' + b 0) ^ 6 + (z x' - b 0) ^ 6) / 2) =
      (fun x' => z x' ^ 6 + 15 * b 0 ^ 2 * z x' ^ 4 + 15 * b 0 ^ 4 * z x' ^ 2 + b 0 ^ 6) from
      funext fun x' => by ring]
    simp only [expect_add, expect_smul, expect_const, ih', h2, h4]
    ring

private lemma E_radSum_pow_eight :
    ∀ (N : ℕ) (b : Fin N → ℝ),
      expect (fun x => radSum b x ^ 8) =
        105 * pow_sum b 2 ^ 4 - 420 * pow_sum b 2 ^ 2 * pow_sum b 4 + 140 * pow_sum b 4 ^ 2 +
          448 * pow_sum b 2 * pow_sum b 6 - 272 * pow_sum b 8 := by
  intro N
  induction N with
  | zero => intro b; unfold expect radSum pow_sum; simp
  | succ N ih =>
    intro b
    have h2 := E_radSum_pow_two N (fun i => b i.succ)
    have h4 := E_radSum_pow_four N (fun i => b i.succ)
    have h6 := E_radSum_pow_six N (fun i => b i.succ)
    rw [expect_radSum_pow_succ, pow_sum_succ, pow_sum_succ, pow_sum_succ, pow_sum_succ]
    generalize hzd : radSum (fun i => b i.succ) = z at h2 h4 h6 ⊢
    have ih' : expect (fun x => z x ^ 8) =
        105 * pow_sum (fun i => b i.succ) 2 ^ 4 -
          420 * pow_sum (fun i => b i.succ) 2 ^ 2 * pow_sum (fun i => b i.succ) 4 +
          140 * pow_sum (fun i => b i.succ) 4 ^ 2 +
          448 * pow_sum (fun i => b i.succ) 2 * pow_sum (fun i => b i.succ) 6 -
          272 * pow_sum (fun i => b i.succ) 8 := by
      rw [← hzd]; exact ih (fun i => b i.succ)
    rw [show (fun x' => ((z x' + b 0) ^ 8 + (z x' - b 0) ^ 8) / 2) =
      (fun x' => z x' ^ 8 + 28 * b 0 ^ 2 * z x' ^ 6 + 70 * b 0 ^ 4 * z x' ^ 4 +
        28 * b 0 ^ 6 * z x' ^ 2 + b 0 ^ 8) from funext fun x' => by ring]
    simp only [expect_add, expect_smul, expect_const, ih', h2, h4, h6]
    ring

private lemma E_radSum_pow_ten :
    ∀ (N : ℕ) (b : Fin N → ℝ),
      expect (fun x => radSum b x ^ 10) =
        945 * pow_sum b 2 ^ 5 - 6300 * pow_sum b 2 ^ 3 * pow_sum b 4 +
          6300 * pow_sum b 2 * pow_sum b 4 ^ 2 + 10080 * pow_sum b 2 ^ 2 * pow_sum b 6 -
          6720 * pow_sum b 4 * pow_sum b 6 - 12240 * pow_sum b 2 * pow_sum b 8 +
          7936 * pow_sum b 10 := by
  intro N
  induction N with
  | zero => intro b; unfold expect radSum pow_sum; simp
  | succ N ih =>
    intro b
    have h2 := E_radSum_pow_two N (fun i => b i.succ)
    have h4 := E_radSum_pow_four N (fun i => b i.succ)
    have h6 := E_radSum_pow_six N (fun i => b i.succ)
    have h8 := E_radSum_pow_eight N (fun i => b i.succ)
    rw [expect_radSum_pow_succ, pow_sum_succ, pow_sum_succ, pow_sum_succ, pow_sum_succ,
      pow_sum_succ]
    generalize hzd : radSum (fun i => b i.succ) = z at h2 h4 h6 h8 ⊢
    have ih' : expect (fun x => z x ^ 10) =
        945 * pow_sum (fun i => b i.succ) 2 ^ 5 -
          6300 * pow_sum (fun i => b i.succ) 2 ^ 3 * pow_sum (fun i => b i.succ) 4 +
          6300 * pow_sum (fun i => b i.succ) 2 * pow_sum (fun i => b i.succ) 4 ^ 2 +
          10080 * pow_sum (fun i => b i.succ) 2 ^ 2 * pow_sum (fun i => b i.succ) 6 -
          6720 * pow_sum (fun i => b i.succ) 4 * pow_sum (fun i => b i.succ) 6 -
          12240 * pow_sum (fun i => b i.succ) 2 * pow_sum (fun i => b i.succ) 8 +
          7936 * pow_sum (fun i => b i.succ) 10 := by
      rw [← hzd]; exact ih (fun i => b i.succ)
    rw [show (fun x' => ((z x' + b 0) ^ 10 + (z x' - b 0) ^ 10) / 2) =
      (fun x' => z x' ^ 10 + 45 * b 0 ^ 2 * z x' ^ 8 + 210 * b 0 ^ 4 * z x' ^ 6 +
        210 * b 0 ^ 6 * z x' ^ 4 + 45 * b 0 ^ 8 * z x' ^ 2 + b 0 ^ 10) from
      funext fun x' => by ring]
    simp only [expect_add, expect_smul, expect_const, ih', h2, h4, h6, h8]
    ring

private lemma E_radSum_pow_four_le {N : ℕ} (b : Fin N → ℝ) :
    expect (fun x => radSum b x ^ 4) ≤ 3 * pow_sum b 2 ^ 2 := by
  rw [E_radSum_pow_four]
  have h4 : 0 ≤ pow_sum b 4 := Finset.sum_nonneg fun i _ => Even.pow_nonneg ⟨2, rfl⟩ _
  linarith

private lemma E_radSum_pow_six_le {N : ℕ} (b : Fin N → ℝ) :
    expect (fun x => radSum b x ^ 6) ≤ 15 * pow_sum b 2 ^ 3 := by
  rw [E_radSum_pow_six]
  have h2 : 0 ≤ pow_sum b 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : 0 ≤ pow_sum b 4 := Finset.sum_nonneg fun i _ => Even.pow_nonneg ⟨2, rfl⟩ _
  have h6_le : pow_sum b 6 ≤ pow_sum b 2 * pow_sum b 4 := by
    unfold pow_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : b i ^ 2 ≤ ∑ j : Fin N, b j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (b j)) (Finset.mem_univ i)
    calc b i ^ 6 = b i ^ 2 * b i ^ 4 := by ring
      _ ≤ (∑ j : Fin N, b j ^ 2) * b i ^ 4 := mul_le_mul_of_nonneg_right hi (Even.pow_nonneg ⟨2, rfl⟩ _)
  nlinarith [mul_nonneg h2 h4]

private lemma E_radSum_pow_ten_le {N : ℕ} (b : Fin N → ℝ) :
    expect (fun x => radSum b x ^ 10) ≤ 945 * pow_sum b 2 ^ 5 := by
  have hgen : ∀ (M : ℕ) (c : Fin M → ℝ) (m : ℕ), m ≤ 5 →
      expect (fun x => radSum c x ^ (2 * m)) ≤
        ((Nat.doubleFactorial (2 * m - 1)) : ℝ) * pow_sum c 2 ^ m := by
    intro M
    induction M with
    | zero =>
      intro c m _; rcases m with _ | m <;> unfold expect radSum pow_sum <;> simp
    | succ M ih =>
      intro c m hm
      rw [expect_radSum_pow_succ, pow_sum_succ]
      have h0_nn : 0 ≤ c 0 ^ 2 := sq_nonneg _
      have hs_nn : 0 ≤ pow_sum (fun i => c i.succ) 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      generalize hzd : radSum (fun i => c i.succ) = z
      have ih_m : ∀ k ≤ 5, expect (fun x => z x ^ (2 * k)) ≤
          ((Nat.doubleFactorial (2 * k - 1)) : ℝ) * pow_sum (fun i => c i.succ) 2 ^ k := by
        intro k hk; rw [← hzd]; exact ih (fun i => c i.succ) k hk
      rcases m with _ | m
      · simp [expect_const]
      rcases m with _ | m
      · rw [show (fun x' => ((z x' + c 0) ^ 2 + (z x' - c 0) ^ 2) / 2) =
          (fun x' => z x' ^ 2 + c 0 ^ 2) from funext fun _ => by ring]
        simp only [expect_add, expect_const]
        have h1 := ih_m 1 (by omega)
        norm_num [Nat.doubleFactorial] at h1 ⊢; linarith
      rcases m with _ | m
      · rw [show (fun x' => ((z x' + c 0) ^ 4 + (z x' - c 0) ^ 4) / 2) =
          (fun x' => z x' ^ 4 + 6 * c 0 ^ 2 * z x' ^ 2 + c 0 ^ 4) from funext fun _ => by ring]
        simp only [expect_add, expect_smul, expect_const]
        have h1 := ih_m 1 (by omega)
        have h2 := ih_m 2 (by omega)
        norm_num [Nat.doubleFactorial] at h1 h2 ⊢
        nlinarith [sq_nonneg (c 0), sq_nonneg (pow_sum (fun i => c i.succ) 2)]
      rcases m with _ | m
      · rw [show (fun x' => ((z x' + c 0) ^ 6 + (z x' - c 0) ^ 6) / 2) =
          (fun x' => z x' ^ 6 + 15 * c 0 ^ 2 * z x' ^ 4 + 15 * c 0 ^ 4 * z x' ^ 2 + c 0 ^ 6) from
          funext fun _ => by ring]
        simp only [expect_add, expect_smul, expect_const]
        have h1 := ih_m 1 (by omega)
        have h2 := ih_m 2 (by omega)
        have h3 := ih_m 3 (by omega)
        norm_num [Nat.doubleFactorial] at h1 h2 h3 ⊢
        nlinarith [sq_nonneg (c 0), pow_nonneg h0_nn 2, pow_nonneg hs_nn 2]
      rcases m with _ | m
      · rw [show (fun x' => ((z x' + c 0) ^ 8 + (z x' - c 0) ^ 8) / 2) =
          (fun x' => z x' ^ 8 + 28 * c 0 ^ 2 * z x' ^ 6 + 70 * c 0 ^ 4 * z x' ^ 4 +
            28 * c 0 ^ 6 * z x' ^ 2 + c 0 ^ 8) from funext fun _ => by ring]
        simp only [expect_add, expect_smul, expect_const]
        have h1 := ih_m 1 (by omega)
        have h2 := ih_m 2 (by omega)
        have h3 := ih_m 3 (by omega)
        have h4 := ih_m 4 (by omega)
        norm_num [Nat.doubleFactorial] at h1 h2 h3 h4 ⊢
        nlinarith [sq_nonneg (c 0), pow_nonneg h0_nn 2, pow_nonneg h0_nn 3,
          pow_nonneg hs_nn 2, pow_nonneg hs_nn 3]
      rcases m with _ | m
      · rw [show (fun x' => ((z x' + c 0) ^ 10 + (z x' - c 0) ^ 10) / 2) =
          (fun x' => z x' ^ 10 + 45 * c 0 ^ 2 * z x' ^ 8 + 210 * c 0 ^ 4 * z x' ^ 6 +
            210 * c 0 ^ 6 * z x' ^ 4 + 45 * c 0 ^ 8 * z x' ^ 2 + c 0 ^ 10) from
          funext fun _ => by ring]
        simp only [expect_add, expect_smul, expect_const]
        have h1 := ih_m 1 (by omega)
        have h2 := ih_m 2 (by omega)
        have h3 := ih_m 3 (by omega)
        have h4 := ih_m 4 (by omega)
        have h5 := ih_m 5 (by omega)
        norm_num [Nat.doubleFactorial] at h1 h2 h3 h4 h5 ⊢
        nlinarith [sq_nonneg (c 0), pow_nonneg h0_nn 2, pow_nonneg h0_nn 3, pow_nonneg h0_nn 4,
          pow_nonneg hs_nn 2, pow_nonneg hs_nn 3, pow_nonneg hs_nn 4]
      · omega
  have h5 := hgen N b 5 (le_refl 5)
  norm_num [Nat.doubleFactorial] at h5
  exact h5

/-! ## Low-Influence Cap (`c0 < 9/20` implies `W1 f ≤ 77/100`) -/

private lemma hermite_bound (z : ℝ) :
    4042912500 * |z| ≤ 1260006516 + 3660186285 * z ^ 2 + (-1008169920) * z ^ 4 +
      191446315 * z ^ 6 + (-17928800) * z ^ 8 + 637696 * z ^ 10 := by
  have key : (1260006516 : ℝ) + 3660186285 * |z| ^ 2 + (-1008169920) * |z| ^ 4 +
      191446315 * |z| ^ 6 + (-17928800) * |z| ^ 8 + 637696 * |z| ^ 10 - 4042912500 * |z| =
      (|z| - 3 / 4) ^ 2 * (|z| - 2) ^ 2 * (|z| - 3) ^ 2 *
        (637696 * |z| ^ 4 + 7333504 * |z| ^ 3 + 32887600 * |z| ^ 2 + 69981024 * |z| + 62222544) := by
    ring
  have hpos : 0 ≤ (|z| - 3 / 4) ^ 2 * (|z| - 2) ^ 2 * (|z| - 3) ^ 2 *
      (637696 * |z| ^ 4 + 7333504 * |z| ^ 3 + 32887600 * |z| ^ 2 + 69981024 * |z| + 62222544) := by
    positivity
  have h : 4042912500 * |z| ≤ 1260006516 + 3660186285 * |z| ^ 2 + (-1008169920) * |z| ^ 4 +
      191446315 * |z| ^ 6 + (-17928800) * |z| ^ 8 + 637696 * |z| ^ 10 := by
    linarith
  rwa [Even.pow_abs (⟨1, rfl⟩ : Even 2), Even.pow_abs (⟨2, rfl⟩ : Even 4),
    Even.pow_abs (⟨3, rfl⟩ : Even 6), Even.pow_abs (⟨4, rfl⟩ : Even 8),
    Even.pow_abs (⟨5, rfl⟩ : Even 10)] at h

private lemma W1_le_of_low_influence {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hf : IsBounded f) (hW : 77 / 100 < W1 f) (hc0 : ∀ i : Fin N, |fc f {i}| < 9 / 20) :
    False := by
  set W := W1 f with hWdef
  have hWpos : 0 < W := by linarith
  set s := Real.sqrt W with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hWpos
  have hss : s * s = W := Real.mul_self_sqrt hWpos.le
  set b : Fin N → ℝ := fun j => fc f {j} / s
  have hb2 : ∀ j, b j ^ 2 = fc f {j} ^ 2 / W := fun j => by
    dsimp [b]; rw [div_pow, sq s, hss]
  have hσ2 : pow_sum b 2 = 1 := by
    unfold pow_sum
    simp_rw [hb2, ← Finset.sum_div]
    change W / W = 1
    exact div_self hWpos.ne'
  have hbβ : ∀ j, b j ^ 2 ≤ 27 / 100 := fun j => by
    rw [hb2, div_le_iff₀ hWpos]
    have h1 : fc f {j} ^ 2 < (9 / 20) ^ 2 := by
      have := hc0 j
      rw [← sq_abs]
      nlinarith [abs_nonneg (fc f {j})]
    linarith
  have hstep : ∀ p : ℕ, Even p → pow_sum b (p + 2) ≤ (27 / 100 : ℝ) * pow_sum b p := by
    intro p hp
    unfold pow_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : 0 ≤ b j ^ p := hp.pow_nonneg _
    calc b j ^ (p + 2) = b j ^ 2 * b j ^ p := by ring
      _ ≤ (27 / 100) * b j ^ p := mul_le_mul_of_nonneg_right (hbβ j) h1
  set t := pow_sum b 4
  set σ6 := pow_sum b 6
  set σ8 := pow_sum b 8
  set σ10 := pow_sum b 10
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun j _ => Even.pow_nonneg ⟨2, rfl⟩ _
  have hσ8nn : 0 ≤ σ8 := Finset.sum_nonneg fun j _ => Even.pow_nonneg ⟨4, rfl⟩ _
  have htβ : t ≤ 27 / 100 := by
    have := hstep 2 ⟨1, rfl⟩
    rw [hσ2, mul_one] at this; exact this
  have hσ6 : σ6 ≤ (27 / 100 : ℝ) * t := hstep 4 ⟨2, rfl⟩
  have hσ10 : σ10 ≤ (27 / 100 : ℝ) * σ8 := hstep 8 ⟨4, rfl⟩
  have hcs1 : t ^ 2 ≤ σ6 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => b j ^ 3)
    have e1 : ∑ i, b i * b i ^ 3 = t := Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (b i ^ 3) ^ 2 = σ6 := Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2] at h
    change t ^ 2 ≤ pow_sum b 2 * σ6 at h
    rw [hσ2, one_mul] at h; exact h
  have hcs2 : σ6 ^ 2 ≤ t * σ8 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => b j ^ 2) (fun j => b j ^ 4)
    have e1 : ∑ i, b i ^ 2 * b i ^ 4 = σ6 := Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (b i ^ 2) ^ 2 = t := Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, (b i ^ 4) ^ 2 = σ8 := Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3] at h; exact h
  have hσ8 : t ^ 3 ≤ σ8 := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; simpa using hσ8nn
    · have h4 : t * t ^ 3 ≤ t * σ8 := by
        have : (t ^ 2) ^ 2 ≤ σ6 ^ 2 := pow_le_pow_left₀ (sq_nonneg t) hcs1 2
        nlinarith
      exact le_of_mul_le_mul_left h4 h
  have hEFZ : expect (fun x => f x * radSum b x) = W / s := by
    have hfun : (fun x => f x * radSum b x) = fun x => ∑ j, b j * (f x * chi {j} x) := by
      funext x
      simp only [radSum, chi, Finset.prod_singleton, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, expect_sum]
    simp only [expect_smul]
    change ∑ j, b j * fc f {j} = W / s
    rw [hWdef, W1, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by dsimp [b]; ring
  have hWs : W / s = s := by rw [div_eq_iff hs0.ne', hss]
  have hFZ : ∀ x, f x * radSum b x ≤ |radSum b x| := fun x => by
    calc f x * radSum b x ≤ |f x * radSum b x| := le_abs_self _
      _ = |f x| * |radSum b x| := abs_mul _ _
      _ ≤ 1 * |radSum b x| := mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)
      _ = |radSum b x| := one_mul _
  have h1 : s ≤ expect (fun x => |radSum b x|) := by
    rw [← hWs, ← hEFZ]; exact expect_mono hFZ
  have h2 : 4042912500 * expect (fun x => |radSum b x|) ≤
      expect (fun x => 1260006516 + 3660186285 * radSum b x ^ 2 + (-1008169920) * radSum b x ^ 4 +
        191446315 * radSum b x ^ 6 + (-17928800) * radSum b x ^ 8 + 637696 * radSum b x ^ 10) := by
    rw [← expect_smul]; exact expect_mono fun x => hermite_bound _
  rw [expect_add, expect_add, expect_add, expect_add, expect_add, expect_const,
    expect_smul, expect_smul, expect_smul, expect_smul, expect_smul,
    E_radSum_pow_two, E_radSum_pow_four, E_radSum_pow_six, E_radSum_pow_eight,
    E_radSum_pow_ten, hσ2] at h2
  have f1 : 0 ≤ (27 / 100 * t - σ6) * (1459014320 + (-4285317120) * t) :=
    mul_nonneg (sub_nonneg.2 hσ6) (by linarith)
  have f2 : 0 ≤ 5060755456 * (27 / 100 * σ8 - σ10) :=
    mul_nonneg (by norm_num) (sub_nonneg.2 hσ10)
  have f3 : 0 ≤ (-((-2928765440) + 5060755456 * (27 / 100 : ℝ))) * (σ8 - t ^ 3) :=
    mul_nonneg (by norm_num) (sub_nonneg.2 hσ8)
  have hK : 4042912500 * s ≤ 3487476486 + (-214438410) * t + 1507452800 * t ^ 2 +
      (27 / 100 : ℝ) * t * (1459014320 + (-4285317120) * t) +
      ((-2928765440) + 5060755456 * (27 / 100 : ℝ)) * t ^ 3 := by
    nlinarith [f1, f2, f3, h1, h2]
  -- `K_{27/100}(t)` is increasing on `[0, 27/100]` and `K_{27/100}(27/100) ≤ 3540000000`:
  have hK_ub : 4042912500 * s ≤ 3540000000 := by
    have hgap : 0 ≤ (27 / 100 - t) * (179495456 + 350417177 * (27 / 100 + t) -
        1562361467 * ((27 / 100 : ℝ) ^ 2 + 27 / 100 * t + t ^ 2)) := by
      refine mul_nonneg (sub_nonneg.2 htβ) ?_
      have hmin : 0 ≤ (27 / 100 - t) * (1562361467 * t + 1562361467 * (27 / 100 : ℝ) - 350417177) := by
        nlinarith [ht0, htβ]
      nlinarith [ht0, htβ, sq_nonneg t]
    nlinarith
  have hs_sq : s ^ 2 ≤ (3540000000 / 4042912500 : ℝ) ^ 2 := by
    have hs_le : s ≤ 3540000000 / 4042912500 := by linarith
    exact pow_le_pow_left₀ hs0.le hs_le 2
  rw [sq, hss] at hs_sq
  norm_num at hs_sq
  linarith

/-! ## Scalar function `D` and `phi` series bounds -/

private noncomputable def phi (x : ℝ) : ℝ :=
  1 - D x / Real.sqrt 2

private lemma D_eq_add_sqrt {t : ℝ} (h1 : |t| ≤ 1) :
    D t = Real.sqrt ((1 + t) / 2) + Real.sqrt ((1 - t) / 2) := by
  obtain ⟨hl, hr⟩ := abs_le.mp h1
  have ha : 0 ≤ (1 + t) / 2 := by linarith
  have hb : 0 ≤ (1 - t) / 2 := by linarith
  have hA := Real.sq_sqrt ha
  have hB := Real.sq_sqrt hb
  have hP : Real.sqrt ((1 + t) / 2) * Real.sqrt ((1 - t) / 2) = Real.sqrt (1 - t ^ 2) / 2 := by
    rw [← Real.sqrt_mul ha, show (1 + t) / 2 * ((1 - t) / 2) = (1 - t ^ 2) / 2 ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  unfold D
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  linear_combination (-1 : ℝ) * hA + (-1 : ℝ) * hB + (-2 : ℝ) * hP

private lemma phi_facts {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ phi x ∧ phi x ≤ 3 / 10 ∧ x ^ 2 = 4 * phi x * (2 - phi x) * (1 - phi x) ^ 2 ∧
      0 ≤ 2 * (1 - phi x) ^ 2 - 1 := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have hu0 : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have hu2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hu1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [sq_nonneg x]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv0 : 0 ≤ D x / Real.sqrt 2 := by unfold D; positivity
  have hv2 : (D x / Real.sqrt 2) ^ 2 = (1 + Real.sqrt (1 - x ^ 2)) / 2 := by
    rw [div_pow, hs2]; unfold D; rw [Real.sq_sqrt (by positivity)]
  have hphi : phi x = 1 - D x / Real.sqrt 2 := rfl
  rw [hphi]
  generalize Real.sqrt (1 - x ^ 2) = u at hu0 hu2 hu1 hv2
  generalize D x / Real.sqrt 2 = v at hv0 hv2
  have hv1 : v ≤ 1 := by nlinarith
  have hv7 : 7 / 10 ≤ v := by nlinarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have hu : u = 2 * v ^ 2 - 1 := by linarith
    subst hu; linear_combination hu2
  · nlinarith

private lemma phi_R_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 3 / 10) :
    0 ≤ (429/8 : ℝ) - (1859/8 : ℝ) * w + (7657/16 : ℝ) * w ^ 2 - (1187/2 : ℝ) * w ^ 3 +
      (7613/16 : ℝ) * w ^ 4 - (1995/8 : ℝ) * w ^ 5 + (1323/16 : ℝ) * w ^ 6 - (63/4 : ℝ) * w ^ 7 +
      (21/16 : ℝ) * w ^ 8 := by
  have hb : 0 ≤ 3 / 10 - w := by linarith
  have key : (429/8 : ℝ) - (1859/8 : ℝ) * w + (7657/16 : ℝ) * w ^ 2 - (1187/2 : ℝ) * w ^ 3 +
      (7613/16 : ℝ) * w ^ 4 - (1995/8 : ℝ) * w ^ 5 + (1323/16 : ℝ) * w ^ 6 - (63/4 : ℝ) * w ^ 7 +
      (21/16 : ℝ) * w ^ 8 =
      (1787500000/2187 : ℝ) * (3/10 - w) ^ 8 +
      (11976250000/2187 : ℝ) * w * (3/10 - w) ^ 7 +
      (11739812500/729 : ℝ) * w ^ 2 * (3/10 - w) ^ 6 +
      (59381225000/2187 : ℝ) * w ^ 3 * (3/10 - w) ^ 5 +
      (62786781875/2187 : ℝ) * w ^ 4 * (3/10 - w) ^ 4 +
      (14211559375/729 : ℝ) * w ^ 5 * (3/10 - w) ^ 3 +
      (72629159725/8748 : ℝ) * w ^ 6 * (3/10 - w) ^ 2 +
      (4434308170/2187 : ℝ) * w ^ 7 * (3/10 - w) +
      (845253083/3888 : ℝ) * w ^ 8 := by ring
  rw [key]; generalize 3 / 10 - w = z at hb ⊢; positivity

private lemma phi_A_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 3 / 10) :
    0 ≤ (835/2 : ℝ) - (25479/8 : ℝ) * w + (21131/2 : ℝ) * w ^ 2 - (80613/4 : ℝ) * w ^ 3 +
      (24391 : ℝ) * w ^ 4 - (155359/8 : ℝ) * w ^ 5 + (10165 : ℝ) * w ^ 6 - (6741/2 : ℝ) * w ^ 7 +
      (642 : ℝ) * w ^ 8 - (107/2 : ℝ) * w ^ 9 := by
  have hb : 0 ≤ 3 / 10 - w := by linarith
  have key : (835/2 : ℝ) - (25479/8 : ℝ) * w + (21131/2 : ℝ) * w ^ 2 - (80613/4 : ℝ) * w ^ 3 +
      (24391 : ℝ) * w ^ 4 - (155359/8 : ℝ) * w ^ 5 + (10165 : ℝ) * w ^ 6 - (6741/2 : ℝ) * w ^ 7 +
      (642 : ℝ) * w ^ 8 - (107/2 : ℝ) * w ^ 9 =
      (417500000000/19683 : ℝ) * (3/10 - w) ^ 9 +
      (311337500000/2187 : ℝ) * w * (3/10 - w) ^ 8 +
      (308785000000/729 : ℝ) * w ^ 2 * (3/10 - w) ^ 7 +
      (4809725750000/6561 : ℝ) * w ^ 3 * (3/10 - w) ^ 6 +
      (1777848400000/2187 : ℝ) * w ^ 4 * (3/10 - w) ^ 5 +
      (436389961250/729 : ℝ) * w ^ 5 * (3/10 - w) ^ 4 +
      (1918996700000/6561 : ℝ) * w ^ 6 * (3/10 - w) ^ 3 +
      (199755744350/2187 : ℝ) * w ^ 7 * (3/10 - w) ^ 2 +
      (12041167960/729 : ℝ) * w ^ 8 * (3/10 - w) +
      (51771557959/39366 : ℝ) * w ^ 9 := by ring
  rw [key]; generalize 3 / 10 - w = z at hb ⊢; positivity

private lemma phi_Q_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 3 / 10) :
    0 ≤ (172937/4 : ℝ) - (4162829/8 : ℝ) * w + (187959953/64 : ℝ) * w ^ 2 -
      (165205393/16 : ℝ) * w ^ 3 + (809882325/32 : ℝ) * w ^ 4 - (366729351/8 : ℝ) * w ^ 5 +
      (2029704625/32 : ℝ) * w ^ 6 - (136676881/2 : ℝ) * w ^ 7 + (57897459 : ℝ) * w ^ 8 -
      (154682901/4 : ℝ) * w ^ 9 + (1297945209/64 : ℝ) * w ^ 10 - (132123603/16 : ℝ) * w ^ 11 +
      (81844083/32 : ℝ) * w ^ 12 - (2328755/4 : ℝ) * w ^ 13 + (1468907/16 : ℝ) * w ^ 14 -
      (35827/4 : ℝ) * w ^ 15 + (3257/8 : ℝ) * w ^ 16 := by
  have hb : 0 ≤ 3 / 10 - w := by linarith
  have key : (172937/4 : ℝ) - (4162829/8 : ℝ) * w + (187959953/64 : ℝ) * w ^ 2 -
      (165205393/16 : ℝ) * w ^ 3 + (809882325/32 : ℝ) * w ^ 4 - (366729351/8 : ℝ) * w ^ 5 +
      (2029704625/32 : ℝ) * w ^ 6 - (136676881/2 : ℝ) * w ^ 7 + (57897459 : ℝ) * w ^ 8 -
      (154682901/4 : ℝ) * w ^ 9 + (1297945209/64 : ℝ) * w ^ 10 - (132123603/16 : ℝ) * w ^ 11 +
      (81844083/32 : ℝ) * w ^ 12 - (2328755/4 : ℝ) * w ^ 13 + (1468907/16 : ℝ) * w ^ 14 -
      (35827/4 : ℝ) * w ^ 15 + (3257/8 : ℝ) * w ^ 16 =
      (432342500000000000000/43046721 : ℝ) * (3/10 - w) ^ 16 +
      (5356419125000000000000/43046721 : ℝ) * w * (3/10 - w) ^ 15 +
      (10369457904687500000000/14348907 : ℝ) * w ^ 2 * (3/10 - w) ^ 14 +
      (112417182865000000000000/43046721 : ℝ) * w ^ 3 * (3/10 - w) ^ 13 +
      (282918735775468750000000/43046721 : ℝ) * w ^ 4 * (3/10 - w) ^ 12 +
      (175259530575237500000000/14348907 : ℝ) * w ^ 5 * (3/10 - w) ^ 11 +
      (746350443875220312500000/43046721 : ℝ) * w ^ 6 * (3/10 - w) ^ 10 +
      (825453214724892125000000/43046721 : ℝ) * w ^ 7 * (3/10 - w) ^ 9 +
      (79868616538645412500000/4782969 : ℝ) * w ^ 8 * (3/10 - w) ^ 8 +
      (494467699787564742500000/43046721 : ℝ) * w ^ 9 * (3/10 - w) ^ 7 +
      (267776585787323470015625/43046721 : ℝ) * w ^ 10 * (3/10 - w) ^ 6 +
      (37650600804518582862500/14348907 : ℝ) * w ^ 11 * (3/10 - w) ^ 5 +
      (72753261120075681408125/86093442 : ℝ) * w ^ 12 * (3/10 - w) ^ 4 +
      (8645750485199775287500/43046721 : ℝ) * w ^ 13 * (3/10 - w) ^ 3 +
      (1906581766625535079025/57395628 : ℝ) * w ^ 14 * (3/10 - w) ^ 2 +
      (147012786720223500815/43046721 : ℝ) * w ^ 15 * (3/10 - w) +
      (56612230175225945167/344373768 : ℝ) * w ^ 16 := by ring
  rw [key]; generalize 3 / 10 - w = z at hb ⊢; positivity

private lemma phi_ge_partial {x : ℝ} (hx : |x| ≤ 1) :
    (1 / 8 : ℝ) * x ^ 2 + (5 / 128 : ℝ) * x ^ 4 + (21 / 1024 : ℝ) * x ^ 6 ≤ phi x := by
  obtain ⟨hw0, hw1, hy, _⟩ := phi_facts hx
  set w := phi x
  have hR := phi_R_nonneg hw0 hw1
  have hid : w - ((1 / 8 : ℝ) * (4 * w * (2 - w) * (1 - w) ^ 2) +
      (5 / 128 : ℝ) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
      (21 / 1024 : ℝ) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3) =
      w ^ 4 * ((429/8 : ℝ) - (1859/8 : ℝ) * w + (7657/16 : ℝ) * w ^ 2 - (1187/2 : ℝ) * w ^ 3 +
        (7613/16 : ℝ) * w ^ 4 - (1995/8 : ℝ) * w ^ 5 + (1323/16 : ℝ) * w ^ 6 - (63/4 : ℝ) * w ^ 7 +
        (21/16 : ℝ) * w ^ 8) := by ring
  have hw4 : 0 ≤ w ^ 4 := by positivity
  have hx4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have hx6 : x ^ 6 = (x ^ 2) ^ 3 := by ring
  have hdiff : 0 ≤ w - ((1 / 8 : ℝ) * x ^ 2 + (5 / 128 : ℝ) * x ^ 4 + (21 / 1024 : ℝ) * x ^ 6) := by
    rw [hx4, hx6, hy, hid]; exact mul_nonneg hw4 hR
  linarith

private noncomputable def tau3 : ℝ :=
  835 / 1024 - Real.sqrt 2 / 2

private lemma tau3_bounds : 0 ≤ tau3 ∧ tau3 ≤ 1 - 7071067 / 10 ^ 7 - 1 / 8 - 5 / 128 - 21 / 1024 := by
  unfold tau3
  have hs_lo : (14142135 / 10 ^ 7 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs_hi : Real.sqrt 2 ≤ 14142136 / 10 ^ 7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  constructor <;> linarith

private lemma phi_le_partial_add_tail {x : ℝ} (hx : |x| ≤ 1) :
    phi x ≤ (1 / 8 : ℝ) * x ^ 2 + (5 / 128 : ℝ) * x ^ 4 + ((21 / 1024 : ℝ) + tau3) * x ^ 6 := by
  obtain ⟨hw0, hw1, hy, hu⟩ := phi_facts hx
  set w := phi x
  set R := (429/8 : ℝ) - (1859/8 : ℝ) * w + (7657/16 : ℝ) * w ^ 2 - (1187/2 : ℝ) * w ^ 3 +
    (7613/16 : ℝ) * w ^ 4 - (1995/8 : ℝ) * w ^ 5 + (1323/16 : ℝ) * w ^ 6 - (63/4 : ℝ) * w ^ 7 +
    (21/16 : ℝ) * w ^ 8
  set M := (2 - w) ^ 3 * (1 - w) ^ 6
  set A := (835 / 16 : ℝ) * M - w * R
  have hA_eq : A = (835/2 : ℝ) - (25479/8 : ℝ) * w + (21131/2 : ℝ) * w ^ 2 - (80613/4 : ℝ) * w ^ 3 +
      (24391 : ℝ) * w ^ 4 - (155359/8 : ℝ) * w ^ 5 + (10165 : ℝ) * w ^ 6 - (6741/2 : ℝ) * w ^ 7 +
      (642 : ℝ) * w ^ 8 - (107/2 : ℝ) * w ^ 9 := by dsimp [A, M, R]; ring
  have hA0 : 0 ≤ A := hA_eq ▸ phi_A_nonneg hw0 hw1
  have hM0 : 0 ≤ M := by
    dsimp [M]; have h1w : 0 ≤ 1 - w := by linarith
    have h2w : 0 ≤ 2 - w := by linarith
    positivity
  set Q := (172937/4 : ℝ) - (4162829/8 : ℝ) * w + (187959953/64 : ℝ) * w ^ 2 -
      (165205393/16 : ℝ) * w ^ 3 + (809882325/32 : ℝ) * w ^ 4 - (366729351/8 : ℝ) * w ^ 5 +
      (2029704625/32 : ℝ) * w ^ 6 - (136676881/2 : ℝ) * w ^ 7 + (57897459 : ℝ) * w ^ 8 -
      (154682901/4 : ℝ) * w ^ 9 + (1297945209/64 : ℝ) * w ^ 10 - (132123603/16 : ℝ) * w ^ 11 +
      (81844083/32 : ℝ) * w ^ 12 - (2328755/4 : ℝ) * w ^ 13 + (1468907/16 : ℝ) * w ^ 14 -
      (35827/4 : ℝ) * w ^ 15 + (3257/8 : ℝ) * w ^ 16
  have hQ0 : 0 ≤ Q := phi_Q_nonneg hw0 hw1
  have hAQ : A ^ 2 - 2048 * M ^ 2 = (2 * (1 - w) ^ 2 - 1) * Q := by dsimp [A, M, R, Q]; ring
  have hAM_sq : 2048 * M ^ 2 ≤ A ^ 2 := by
    have : 0 ≤ (2 * (1 - w) ^ 2 - 1) * Q := mul_nonneg hu hQ0
    linarith
  have hAM : 32 * Real.sqrt 2 * M ≤ A := by
    have hsq : (32 * Real.sqrt 2 * M) ^ 2 ≤ A ^ 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (32 * Real.sqrt 2 * M) ^ 2 = 1024 * Real.sqrt 2 ^ 2 * M ^ 2 := by ring
        _ = 2048 * M ^ 2 := by rw [hs2]; ring
        _ ≤ A ^ 2 := hAM_sq
    exact le_of_sq_le_sq hsq hA0
  have hid : (1 / 8 : ℝ) * (4 * w * (2 - w) * (1 - w) ^ 2) +
      (5 / 128 : ℝ) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
      ((21 / 1024 : ℝ) + tau3) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 - w =
      w ^ 3 * (A - 32 * Real.sqrt 2 * M) := by
    dsimp [A, M, R, tau3]; ring
  have hx4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have hx6 : x ^ 6 = (x ^ 2) ^ 3 := by ring
  have hdiff : 0 ≤ (1 / 8 : ℝ) * x ^ 2 + (5 / 128 : ℝ) * x ^ 4 + ((21 / 1024 : ℝ) + tau3) * x ^ 6 - w := by
    rw [hx4, hx6, hy, hid]; exact mul_nonneg (pow_nonneg hw0 3) (sub_nonneg.2 hAM)
  linarith

private lemma phi_le_quad {x : ℝ} (hx : |x| ≤ 1) :
    phi x ≤ (1 / 8 : ℝ) * x ^ 2 + (17 / 100 : ℝ) * x ^ 4 := by
  have h := phi_le_partial_add_tail hx
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have hx6 : x ^ 6 ≤ x ^ 4 := by
    have : x ^ 6 = x ^ 4 * x ^ 2 := by ring
    rw [this]; nlinarith [pow_nonneg (sq_nonneg x) 2]
  have htau := tau3_bounds
  have hcoef : (21 / 1024 : ℝ) + tau3 ≥ 0 := by linarith [htau.1]
  have h5 : (5 / 128 : ℝ) + ((21 / 1024 : ℝ) + tau3) ≤ 17 / 100 := by linarith [htau.2]
  nlinarith [pow_nonneg (sq_nonneg x) 2]

private lemma D_sub_rho_lower_of_sq_le {B ρ : ℝ} (hB : |B| ≤ 1) (hρ : |ρ| ≤ 1) :
    ((Real.sqrt 2 / 8 : ℝ) * ρ ^ 2 + (5 * Real.sqrt 2 / 128 : ℝ) * ρ ^ 4) * (1 - B ^ 2) ≤
      D (ρ * B) - D |ρ| := by
  have hB2 : 0 ≤ B ^ 2 ∧ B ^ 2 ≤ 1 := ⟨sq_nonneg B, by nlinarith [sq_abs B, abs_nonneg B]⟩
  have hρ2 : 0 ≤ ρ ^ 2 ∧ ρ ^ 2 ≤ 1 := ⟨sq_nonneg ρ, by nlinarith [sq_abs ρ, abs_nonneg ρ]⟩
  have h1s : 0 ≤ 1 - B ^ 2 := by linarith [hB2.2]
  have h1t : 0 ≤ 1 - ρ ^ 2 := by linarith [hρ2.2]
  have hinner : (1 - B ^ 2) * 1 + B ^ 2 * Real.sqrt (1 - ρ ^ 2) ≤ Real.sqrt (1 - ρ ^ 2 * B ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq_r : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1t
    have hdiff : (1 - ρ ^ 2 * B ^ 2) - ((1 - B ^ 2) * 1 + B ^ 2 * Real.sqrt (1 - ρ ^ 2)) ^ 2 =
        (1 - B ^ 2) * B ^ 2 * (1 - Real.sqrt (1 - ρ ^ 2)) ^ 2 := by
      generalize Real.sqrt (1 - ρ ^ 2) = r at hsq_r ⊢
      have hid : (1 - ρ ^ 2 * B ^ 2) = (1 - B ^ 2) * 1 ^ 2 + B ^ 2 * (1 - ρ ^ 2) := by ring
      rw [hid, ← hsq_r]; ring
    have hnn : 0 ≤ (1 - B ^ 2) * B ^ 2 * (1 - Real.sqrt (1 - ρ ^ 2)) ^ 2 := by positivity
    linarith
  have houter : (1 - B ^ 2) * Real.sqrt 2 + B ^ 2 * D |ρ| ≤ D (ρ * B) := by
    unfold D
    rw [sq_abs]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hR : Real.sqrt (1 + Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 + Real.sqrt (1 - ρ ^ 2) :=
      Real.sq_sqrt (by positivity)
    refine Real.le_sqrt_of_sq_le ?_
    have hstep1 : ((1 - B ^ 2) * Real.sqrt 2 + B ^ 2 * Real.sqrt (1 + Real.sqrt (1 - ρ ^ 2))) ^ 2 ≤
        (1 - B ^ 2) * 2 + B ^ 2 * (1 + Real.sqrt (1 - ρ ^ 2)) := by
      have hdiff : (1 - B ^ 2) * 2 + B ^ 2 * (1 + Real.sqrt (1 - ρ ^ 2)) -
          ((1 - B ^ 2) * Real.sqrt 2 + B ^ 2 * Real.sqrt (1 + Real.sqrt (1 - ρ ^ 2))) ^ 2 =
          (1 - B ^ 2) * B ^ 2 * (Real.sqrt 2 - Real.sqrt (1 + Real.sqrt (1 - ρ ^ 2))) ^ 2 := by
        calc (1 - B ^ 2) * 2 + B ^ 2 * (1 + Real.sqrt (1 - ρ ^ 2)) -
              ((1 - B ^ 2) * Real.sqrt 2 + B ^ 2 * Real.sqrt (1 + Real.sqrt (1 - ρ ^ 2))) ^ 2
            = (1 - B ^ 2) * Real.sqrt 2 ^ 2 + B ^ 2 * Real.sqrt (1 + Real.sqrt (1 - ρ ^ 2)) ^ 2 -
              ((1 - B ^ 2) * Real.sqrt 2 + B ^ 2 * Real.sqrt (1 + Real.sqrt (1 - ρ ^ 2))) ^ 2 := by
                rw [h2, hR]
          _ = _ := by ring
      have hnn : 0 ≤ (1 - B ^ 2) * B ^ 2 *
          (Real.sqrt 2 - Real.sqrt (1 + Real.sqrt (1 - ρ ^ 2))) ^ 2 := by positivity
      linarith
    have hstep2 : (1 - B ^ 2) * 2 + B ^ 2 * (1 + Real.sqrt (1 - ρ ^ 2)) =
        1 + ((1 - B ^ 2) * 1 + B ^ 2 * Real.sqrt (1 - ρ ^ 2)) := by ring
    have hstep3 : (ρ * B) ^ 2 = ρ ^ 2 * B ^ 2 := by ring
    rw [hstep3]
    linarith
  have hphi : (1 / 8 : ℝ) * ρ ^ 2 + (5 / 128 : ℝ) * ρ ^ 4 ≤ phi |ρ| := by
    have h1 := phi_ge_partial (x := |ρ|) (by simpa using hρ)
    have h6 : 0 ≤ (21 / 1024 : ℝ) * |ρ| ^ 6 := by positivity
    rw [sq_abs] at h1
    have h4 : |ρ| ^ 4 = ρ ^ 4 := by
      calc |ρ| ^ 4 = (|ρ| ^ 2) ^ 2 := by ring
        _ = (ρ ^ 2) ^ 2 := by rw [sq_abs]
        _ = ρ ^ 4 := by ring
    linarith
  have hD_gap : (Real.sqrt 2 / 8 : ℝ) * ρ ^ 2 + (5 * Real.sqrt 2 / 128 : ℝ) * ρ ^ 4 ≤
      Real.sqrt 2 - D |ρ| := by
    have hs2 : 0 < Real.sqrt 2 := by positivity
    have hphi_eq : Real.sqrt 2 * phi |ρ| = Real.sqrt 2 - D |ρ| := by
      unfold phi; field_simp
    have := mul_le_mul_of_nonneg_left hphi hs2.le
    rw [hphi_eq] at this
    linarith
  have hmul := mul_le_mul_of_nonneg_right hD_gap h1s
  linarith

/-! ## Two-point `D` bound for `(A, B)` decomposition -/

private lemma D_sub_quad_term_aux {u p q : ℝ} (hu : |u| ≤ 1 / 4)
    (hp_pos : 0 < p) (hq_pos : 0 < q) (hp2 : p ^ 2 = 1 + u) (hq2 : q ^ 2 = 1 - u) :
    p / (1 + u) ^ 2 + q / (1 - u) ^ 2 ≤ 2 + 42 / 10 * u ^ 2 := by
  have hu_abs := abs_le.mp hu
  have hu2_le : u ^ 2 ≤ 1 / 16 := by nlinarith [hu_abs.1, hu_abs.2]
  have hnum : p / (1 + u) ^ 2 + q / (1 - u) ^ 2 = (p ^ 3 + q ^ 3) / (p * q) ^ 3 := by
    have hp4 : (1 + u) ^ 2 = p ^ 4 := by rw [← hp2]; ring
    have hq4 : (1 - u) ^ 2 = q ^ 4 := by rw [← hq2]; ring
    rw [hp4, hq4]; field_simp [hp_pos.ne', hq_pos.ne']; ring
  rw [hnum, div_le_iff₀ (by positivity)]
  have hp3_ub : p ^ 3 + q ^ 3 ≤ 2 + 3 / 4 * u ^ 2 + 1 / 4 * u ^ 4 := by
    have hpq_ub : p * q ≤ 1 - 1 / 2 * u ^ 2 := by
      have hsq : (p * q) ^ 2 ≤ (1 - 1 / 2 * u ^ 2) ^ 2 := by
        rw [mul_pow, hp2, hq2]
        have hd : (1 - 1 / 2 * u ^ 2) ^ 2 - (1 + u) * (1 - u) = 1 / 4 * u ^ 4 := by ring
        have hnn : 0 ≤ 1 / 4 * u ^ 4 := by positivity
        linarith
      exact le_of_sq_le_sq hsq (by linarith)
    have hpq3_ub : (p * q) ^ 3 ≤ 1 - 3 / 2 * u ^ 2 + 3 / 4 * u ^ 4 := by
      have h1u2 : 0 ≤ 1 - u ^ 2 := by linarith
      have h3 : (p * q) ^ 3 = (p * q) * (1 - u ^ 2) := by
        calc (p * q) ^ 3 = (p * q) * ((p * q) ^ 2) := by ring
          _ = (p * q) * (p ^ 2 * q ^ 2) := by ring
          _ = (p * q) * ((1 + u) * (1 - u)) := by rw [hp2, hq2]
          _ = (p * q) * (1 - u ^ 2) := by ring
      rw [h3]
      have hm := mul_le_mul_of_nonneg_right hpq_ub h1u2
      have hd : (1 - 3 / 2 * u ^ 2 + 3 / 4 * u ^ 4) - (1 - 1 / 2 * u ^ 2) * (1 - u ^ 2) =
          1 / 4 * u ^ 4 := by ring
      have hnn : 0 ≤ 1 / 4 * u ^ 4 := by positivity
      linarith
    have hsq : (p ^ 3 + q ^ 3) ^ 2 ≤ (2 + 3 / 4 * u ^ 2 + 1 / 4 * u ^ 4) ^ 2 := by
      have hp6 : (p ^ 3) ^ 2 = (1 + u) ^ 3 := by rw [← hp2]; ring
      have hq6 : (q ^ 3) ^ 2 = (1 - u) ^ 3 := by rw [← hq2]; ring
      have hL_sq : (p ^ 3 + q ^ 3) ^ 2 = 2 + 6 * u ^ 2 + 2 * (p * q) ^ 3 := by
        calc (p ^ 3 + q ^ 3) ^ 2 = (p ^ 3) ^ 2 + (q ^ 3) ^ 2 + 2 * (p * q) ^ 3 := by ring
          _ = (1 + u) ^ 3 + (1 - u) ^ 3 + 2 * (p * q) ^ 3 := by rw [hp6, hq6]
          _ = 2 + 6 * u ^ 2 + 2 * (p * q) ^ 3 := by ring
      rw [hL_sq]
      have hdiff : (2 + 3 / 4 * u ^ 2 + 1 / 4 * u ^ 4) ^ 2 -
          (2 + 6 * u ^ 2 + 2 * (1 - 3 / 2 * u ^ 2 + 3 / 4 * u ^ 4)) =
          u ^ 4 * (1 / 16 + 3 / 8 * u ^ 2 + 1 / 16 * u ^ 4) := by ring
      have hnn : 0 ≤ u ^ 4 * (1 / 16 + 3 / 8 * u ^ 2 + 1 / 16 * u ^ 4) := by positivity
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hpq3_lb : 1 - 3 / 2 * u ^ 2 ≤ (p * q) ^ 3 := by
    have hpq6 : ((p * q) ^ 3) ^ 2 = (1 - u ^ 2) ^ 3 := by
      calc ((p * q) ^ 3) ^ 2 = ((p * q) ^ 2) ^ 3 := by ring
        _ = (p ^ 2 * q ^ 2) ^ 3 := by rw [mul_pow]
        _ = ((1 + u) * (1 - u)) ^ 3 := by rw [hp2, hq2]
        _ = (1 - u ^ 2) ^ 3 := by ring
    have hsq : (1 - 3 / 2 * u ^ 2) ^ 2 ≤ ((p * q) ^ 3) ^ 2 := by
      rw [hpq6]
      have hd : (1 - u ^ 2) ^ 3 - (1 - 3 / 2 * u ^ 2) ^ 2 = u ^ 4 * (3 / 4 - u ^ 2) := by ring
      have hnn : 0 ≤ u ^ 4 * (3 / 4 - u ^ 2) := mul_nonneg (by positivity) (by linarith)
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hpoly : 2 + 3 / 4 * u ^ 2 + 1 / 4 * u ^ 4 ≤ (2 + 42 / 10 * u ^ 2) * (1 - 3 / 2 * u ^ 2) := by
    have hdiff : (2 + 42 / 10 * u ^ 2) * (1 - 3 / 2 * u ^ 2) - (2 + 3 / 4 * u ^ 2 + 1 / 4 * u ^ 4) =
        u ^ 2 * (9 / 20 - 131 / 20 * u ^ 2) := by ring
    have hpos : 0 ≤ u ^ 2 * (9 / 20 - 131 / 20 * u ^ 2) := mul_nonneg (sq_nonneg u) (by linarith)
    linarith
  calc p ^ 3 + q ^ 3 ≤ 2 + 3 / 4 * u ^ 2 + 1 / 4 * u ^ 4 := hp3_ub
    _ ≤ (2 + 42 / 10 * u ^ 2) * (1 - 3 / 2 * u ^ 2) := hpoly
    _ ≤ (2 + 42 / 10 * u ^ 2) * (p * q) ^ 3 :=
        mul_le_mul_of_nonneg_left hpq3_lb (by positivity)

private lemma D_sub_quar_term_aux {u : ℝ} (hu : |u| ≤ 1 / 4) :
    Real.sqrt (1 + u) / (1 + u) ^ 4 + Real.sqrt (1 - u) / (1 - u) ^ 4 ≤ 33 / 10 := by
  have hu_abs := abs_le.mp hu
  have hsym : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 4 →
      Real.sqrt (1 + v) / (1 + v) ^ 4 + Real.sqrt (1 - v) / (1 - v) ^ 4 ≤ 33 / 10 := by
    intro v hv0 hv1
    rcases le_or_gt v (3 / 16) with hv_lo | hv_hi
    · have h1 : Real.sqrt (1 + v) / (1 + v) ^ 4 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hsq : Real.sqrt (1 + v) ≤ 1 + v := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        have h3 : 1 + v ≤ (1 + v) ^ 4 := by
          have : (1 : ℝ) ≤ (1 + v) ^ 3 := one_le_pow₀ (by linarith)
          nlinarith
        linarith
      have h2 : Real.sqrt (1 - v) / (1 - v) ^ 4 ≤ 65536 / 28561 := by
        have hmv : 13 / 16 ≤ 1 - v := by linarith
        have hsq : Real.sqrt (1 - v) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
        have hpow : (13 / 16 : ℝ) ^ 4 ≤ (1 - v) ^ 4 := pow_le_pow_left₀ (by norm_num) hmv 4
        rw [div_le_iff₀ (by positivity)]
        calc Real.sqrt (1 - v) ≤ 1 := hsq
          _ = (65536 / 28561 : ℝ) * (13 / 16) ^ 4 := by norm_num
          _ ≤ (65536 / 28561 : ℝ) * (1 - v) ^ 4 := by gcongr
      linarith
    · have h1 : Real.sqrt (1 + v) / (1 + v) ^ 4 ≤ (4096 / 6859 : ℝ) * (92 / 100) := by
        have hpv : 19 / 16 ≤ 1 + v := by linarith
        have hinv : 1 / (1 + v) ≤ 16 / 19 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have hsq_inv : Real.sqrt (1 / (1 + v)) ≤ 92 / 100 := by
          rw [Real.sqrt_le_iff]
          refine ⟨by norm_num, ?_⟩
          linarith [show (92 / 100 : ℝ) ^ 2 = 8464 / 10000 by norm_num]
        have hrew : Real.sqrt (1 + v) / (1 + v) ^ 4 =
            Real.sqrt (1 / (1 + v)) * (1 / (1 + v)) ^ 3 := by
          have hp0 : 0 < 1 + v := by linarith
          rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
          field_simp [hp0.ne']
          exact Real.sq_sqrt hp0.le
        rw [hrew]
        have hpow3 : (1 / (1 + v)) ^ 3 ≤ (16 / 19 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hinv 3
        have hmul := mul_le_mul hsq_inv hpow3 (by positivity) (by norm_num)
        linarith [show (92 / 100 : ℝ) * (16 / 19) ^ 3 = (4096 / 6859 : ℝ) * (92 / 100) by norm_num]
      have h2 : Real.sqrt (1 - v) / (1 - v) ^ 4 ≤ (64 / 27 : ℝ) * (116 / 100) := by
        have hmv : 3 / 4 ≤ 1 - v := by linarith
        have hinv : 1 / (1 - v) ≤ 4 / 3 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have hsq_inv : Real.sqrt (1 / (1 - v)) ≤ 116 / 100 := by
          rw [Real.sqrt_le_iff]
          refine ⟨by norm_num, ?_⟩
          linarith [show (116 / 100 : ℝ) ^ 2 = 13456 / 10000 by norm_num]
        have hrew : Real.sqrt (1 - v) / (1 - v) ^ 4 =
            Real.sqrt (1 / (1 - v)) * (1 / (1 - v)) ^ 3 := by
          have hm0 : 0 < 1 - v := by linarith
          rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
          field_simp [hm0.ne']
          exact Real.sq_sqrt hm0.le
        rw [hrew]
        have hpow3 : (1 / (1 - v)) ^ 3 ≤ (4 / 3 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hinv 3
        have hmul := mul_le_mul hsq_inv hpow3 (by positivity) (by norm_num)
        linarith [show (116 / 100 : ℝ) * (4 / 3) ^ 3 = (64 / 27 : ℝ) * (116 / 100) by norm_num]
      linarith
  rcases le_or_gt 0 u with hu0 | hu0
  · exact hsym u hu0 hu_abs.2
  · have hsym' := hsym (-u) (by linarith) (by linarith)
    have heq : Real.sqrt (1 + u) / (1 + u) ^ 4 + Real.sqrt (1 - u) / (1 - u) ^ 4 =
        Real.sqrt (1 + -u) / (1 + -u) ^ 4 + Real.sqrt (1 - -u) / (1 - -u) ^ 4 := by
      rw [show (1 + -u) = 1 - u by ring, show (1 - -u) = 1 + u by ring, add_comm]
    rw [heq]; exact hsym'

private lemma D_sub_combine_aux {a u S2 S4 : ℝ}
    (hS2 : S2 ≤ (2 + 42 / 10 * u ^ 2) / Real.sqrt 2)
    (hS4 : 17 / 100 * S4 ≤ 2 / 5) :
    (1 / 8 : ℝ) * a ^ 2 * S2 + (17 / 100 : ℝ) * a ^ 4 * S4 ≤
      (Real.sqrt 2 / 8 + 38 / 100 * u ^ 2) * a ^ 2 + 2 / 5 * a ^ 4 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hs2_ge : (141 / 100 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h1 : (1 / 8 : ℝ) * 2 / Real.sqrt 2 = Real.sqrt 2 / 8 := by
    rw [div_eq_iff hs2_ne]; nlinarith [hs2]
  have h2 : (1 / 8 : ℝ) * (42 / 10) / Real.sqrt 2 ≤ 38 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h_quad : (1 / 8 : ℝ) * a ^ 2 * S2 ≤ (Real.sqrt 2 / 8 + 38 / 100 * u ^ 2) * a ^ 2 := by
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    have hmul := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ (1 / 8 : ℝ) * a ^ 2)
    have h_eq : (1 / 8 : ℝ) * a ^ 2 * ((2 + 42 / 10 * u ^ 2) / Real.sqrt 2) =
        ((1 / 8 : ℝ) * 2 / Real.sqrt 2 + ((1 / 8 : ℝ) * (42 / 10) / Real.sqrt 2) * u ^ 2) * a ^ 2 := by
      ring
    have h_ub : ((1 / 8 : ℝ) * 2 / Real.sqrt 2 + ((1 / 8 : ℝ) * (42 / 10) / Real.sqrt 2) * u ^ 2) * a ^ 2 ≤
        (Real.sqrt 2 / 8 + 38 / 100 * u ^ 2) * a ^ 2 := by
      rw [h1]
      gcongr
    linarith
  have h_quar : (17 / 100 : ℝ) * a ^ 4 * S4 ≤ 2 / 5 * a ^ 4 := by
    have ha4 : 0 ≤ a ^ 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hS4 ha4
    linarith
  linarith

private lemma D_eq_half_sqrt {x : ℝ} (hx : |x| ≤ 1) :
    D x = Real.sqrt ((1 + x) / 2) + Real.sqrt ((1 - x) / 2) := by
  have hx_abs := abs_le.mp hx
  have h1p : 0 ≤ (1 + x) / 2 := by linarith
  have h1m : 0 ≤ (1 - x) / 2 := by linarith
  have hD_nn : 0 ≤ D x := Real.sqrt_nonneg _
  have hR_nn : 0 ≤ Real.sqrt ((1 + x) / 2) + Real.sqrt ((1 - x) / 2) := by positivity
  have hsq : D x ^ 2 = (Real.sqrt ((1 + x) / 2) + Real.sqrt ((1 - x) / 2)) ^ 2 := by
    unfold D
    rw [Real.sq_sqrt (by positivity)]
    have hprod : Real.sqrt ((1 + x) / 2) * Real.sqrt ((1 - x) / 2) = Real.sqrt (1 - x ^ 2) / 2 := by
      rw [← Real.sqrt_mul h1p]
      have hid : (1 + x) / 2 * ((1 - x) / 2) = (1 - x ^ 2) / 4 := by ring
      rw [hid, Real.sqrt_div (by nlinarith [hx_abs.1, hx_abs.2]), show Real.sqrt 4 = 2 by norm_num]
    calc 1 + Real.sqrt (1 - x ^ 2)
        = (1 + x) / 2 + (1 - x) / 2 + 2 * (Real.sqrt (1 - x ^ 2) / 2) := by ring
      _ = Real.sqrt ((1 + x) / 2) ^ 2 + Real.sqrt ((1 - x) / 2) ^ 2 +
            2 * (Real.sqrt ((1 + x) / 2) * Real.sqrt ((1 - x) / 2)) := by
          rw [Real.sq_sqrt h1p, Real.sq_sqrt h1m, hprod]
      _ = (Real.sqrt ((1 + x) / 2) + Real.sqrt ((1 - x) / 2)) ^ 2 := by ring
  nlinarith [sq_nonneg (D x - (Real.sqrt ((1 + x) / 2) + Real.sqrt ((1 - x) / 2)))]

private lemma D_sub_half_add_sub_le {u a : ℝ} (hu : |u| ≤ 1 / 4) (hua : |u| + |a| ≤ 1) :
    D u - (D (u + a) + D (u - a)) / 2 ≤
      (Real.sqrt 2 / 8 + 38 / 100 * u ^ 2) * a ^ 2 + 2 / 5 * a ^ 4 := by
  have hu_abs := abs_le.mp hu
  have hua_abs := abs_le.mp (show |a| ≤ 1 - |u| by linarith)
  have hpu_pos : 0 < 1 + u := by linarith
  have hmu_pos : 0 < 1 - u := by linarith
  set p := Real.sqrt (1 + u)
  set q := Real.sqrt (1 - u)
  have hp_pos : 0 < p := Real.sqrt_pos.mpr hpu_pos
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hmu_pos
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt hpu_pos.le
  have hq2 : q ^ 2 = 1 - u := Real.sq_sqrt hmu_pos.le
  have hua1 : |u + a| ≤ 1 := (abs_add_le u a).trans hua
  have hua2 : |u - a| ≤ 1 := (abs_sub_le u 0 a).trans (by simpa using hua)
  have hxp : |a / (1 + u)| ≤ 1 := by
    rw [abs_div, abs_of_pos hpu_pos, div_le_one hpu_pos]
    linarith [abs_nonneg u, le_abs_self (-u), neg_le_abs u]
  have hxm : |a / (1 - u)| ≤ 1 := by
    rw [abs_div, abs_of_pos hmu_pos, div_le_one hmu_pos]
    linarith [abs_nonneg u, le_abs_self u]
  have hD_add_sub : D (u + a) + D (u - a) = p * D (a / (1 + u)) + q * D (a / (1 - u)) := by
    rw [D_eq_half_sqrt hua1, D_eq_half_sqrt hua2, D_eq_half_sqrt hxp, D_eq_half_sqrt hxm]
    have e1 : p * Real.sqrt ((1 + a / (1 + u)) / 2) = Real.sqrt ((1 + u + a) / 2) := by
      rw [← Real.sqrt_mul hpu_pos.le]
      congr 1; field_simp [hpu_pos.ne']
    have e2 : p * Real.sqrt ((1 - a / (1 + u)) / 2) = Real.sqrt ((1 + u - a) / 2) := by
      rw [← Real.sqrt_mul hpu_pos.le]
      congr 1; field_simp [hpu_pos.ne']
    have e3 : q * Real.sqrt ((1 + a / (1 - u)) / 2) = Real.sqrt ((1 - u + a) / 2) := by
      rw [← Real.sqrt_mul hmu_pos.le]
      congr 1; field_simp [hmu_pos.ne']
    have e4 : q * Real.sqrt ((1 - a / (1 - u)) / 2) = Real.sqrt ((1 - u - a) / 2) := by
      rw [← Real.sqrt_mul hmu_pos.le]
      congr 1; field_simp [hmu_pos.ne']
    rw [mul_add, mul_add, e1, e2, e3, e4]
    have h1a : (1 + (u + a)) / 2 = (1 + u + a) / 2 := by ring
    have h2a : (1 - (u + a)) / 2 = (1 - u - a) / 2 := by ring
    have h3a : (1 + (u - a)) / 2 = (1 + u - a) / 2 := by ring
    have h4a : (1 - (u - a)) / 2 = (1 - u + a) / 2 := by ring
    rw [h1a, h2a, h3a, h4a]
    ring
  have hDu : 2 * D u = (p + q) * Real.sqrt 2 := by
    have h0 : |u| ≤ 1 := by linarith
    have h0' : |u + 0| ≤ 1 := by simpa using h0
    rw [D_eq_half_sqrt h0]
    have hp_eq : p * Real.sqrt 2 = 2 * Real.sqrt ((1 + u) / 2) := by
      have : (2 : ℝ) = Real.sqrt 4 := by norm_num
      rw [← Real.sqrt_mul hpu_pos.le, this, ← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    have hq_eq : q * Real.sqrt 2 = 2 * Real.sqrt ((1 - u) / 2) := by
      have : (2 : ℝ) = Real.sqrt 4 := by norm_num
      rw [← Real.sqrt_mul hmu_pos.le, this, ← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    linarith
  have h_phi_eq : D u - (D (u + a) + D (u - a)) / 2 =
      (p * phi (a / (1 + u)) + q * phi (a / (1 - u))) / Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hD_phi : ∀ x, D x = Real.sqrt 2 * (1 - phi x) := fun x => by
      unfold phi; field_simp [hs2]; ring
    rw [hD_add_sub, hD_phi (a / (1 + u)), hD_phi (a / (1 - u))]
    have hDu' : D u = (p + q) * Real.sqrt 2 / 2 := by linarith
    rw [hDu']
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hs2]
    rw [hs2_sq]; ring
  have hphi1 := phi_le_quad hxp
  have hphi2 := phi_le_quad hxm
  set S2 := (p / (1 + u) ^ 2 + q / (1 - u) ^ 2) / Real.sqrt 2
  set S4 := (p / (1 + u) ^ 4 + q / (1 - u) ^ 4) / Real.sqrt 2
  have hbound1 : D u - (D (u + a) + D (u - a)) / 2 ≤
      (1 / 8 : ℝ) * a ^ 2 * S2 + (17 / 100 : ℝ) * a ^ 4 * S4 := by
    rw [h_phi_eq]
    have hs2_pos : 0 < Real.sqrt 2 := by positivity
    have hcomb : p * phi (a / (1 + u)) + q * phi (a / (1 - u)) ≤
        p * ((1 / 8 : ℝ) * (a / (1 + u)) ^ 2 + (17 / 100 : ℝ) * (a / (1 + u)) ^ 4) +
        q * ((1 / 8 : ℝ) * (a / (1 - u)) ^ 2 + (17 / 100 : ℝ) * (a / (1 - u)) ^ 4) := by
      gcongr
    have hdiv := div_le_div_of_nonneg_right hcomb hs2_pos.le
    have hid : (p * ((1 / 8 : ℝ) * (a / (1 + u)) ^ 2 + (17 / 100 : ℝ) * (a / (1 + u)) ^ 4) +
          q * ((1 / 8 : ℝ) * (a / (1 - u)) ^ 2 + (17 / 100 : ℝ) * (a / (1 - u)) ^ 4)) / Real.sqrt 2 =
        (1 / 8 : ℝ) * a ^ 2 * S2 + (17 / 100 : ℝ) * a ^ 4 * S4 := by
      dsimp [S2, S4]
      field_simp [hpu_pos.ne', hmu_pos.ne', hs2_pos.ne']
      ring
    linarith
  have h_quad_term : S2 ≤ (2 + 42 / 10 * u ^ 2) / Real.sqrt 2 := by
    dsimp [S2]
    exact div_le_div_of_nonneg_right (D_sub_quad_term_aux hu hp_pos hq_pos hp2 hq2) (by positivity)
  have h_quar_term : 17 / 100 * S4 ≤ 2 / 5 := by
    dsimp [S4]
    have hq_le := D_sub_quar_term_aux hu
    have hpq_eq : Real.sqrt (1 + u) / (1 + u) ^ 4 + Real.sqrt (1 - u) / (1 - u) ^ 4 =
        p / (1 + u) ^ 4 + q / (1 - u) ^ 4 := rfl
    rw [hpq_eq] at hq_le
    have hs2_ge : (141 / 100 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hs2_pos : 0 < Real.sqrt 2 := by positivity
    have hS4_le : (p / (1 + u) ^ 4 + q / (1 - u) ^ 4) / Real.sqrt 2 ≤ (33 / 10) / (141 / 100) := by
      rw [div_le_div_iff₀ hs2_pos (by norm_num)]
      nlinarith
    linarith
  exact le_trans hbound1 (D_sub_combine_aux h_quad_term h_quar_term)

private lemma fc_radSum {N : ℕ} (b : Fin N → ℝ) (S : Finset (Fin N)) :
    fc (radSum b) S = ∑ i : Fin N, b i * (if ({i} : Finset (Fin N)) = S then 1 else 0) := by
  unfold fc
  have h1 : ∀ x, radSum b x * chi S x = ∑ i : Fin N, b i * (chi {i} x * chi S x) := by
    intro x
    simp only [radSum, chi, Finset.prod_singleton, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h1, expect_sum, expect_smul, expect_chi_mul]

private lemma fc_radSum_singleton {N : ℕ} (b : Fin N → ℝ) (j : Fin N) :
    fc (radSum b) {j} = b j := by
  rw [fc_radSum]
  have h : ∀ i : Fin N, b i * (if ({i} : Finset (Fin N)) = {j} then (1 : ℝ) else 0) =
      if i = j then b j else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij; simp
    · have : ({i} : Finset (Fin N)) ≠ {j} := by simpa using hij
      simp [hij, this]
  simp_rw [h]; simp

private lemma fc_radSum_ne_one {N : ℕ} (b : Fin N → ℝ) {S : Finset (Fin N)} (hS : S.card ≠ 1) :
    fc (radSum b) S = 0 := by
  rw [fc_radSum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne : ({i} : Finset (Fin N)) ≠ S := by
    intro heq; apply hS; rw [← heq]; simp
  simp [hne]

private lemma fc_sub_eq {N : ℕ} (f g : (Fin N → Bool) → ℝ) (S : Finset (Fin N)) :
    fc (fun x => f x - g x) S = fc f S - fc g S := by
  unfold fc
  have h : (fun x => (f x - g x) * chi S x) = fun x => f x * chi S x - g x * chi S x := by
    funext x; ring
  rw [h, expect_sub]

private lemma fc_sub_radSum_eq_zero {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbal : IsBalanced g)
    (S : Finset (Fin N)) (hS : S.card < 2) :
    fc (fun x => g x - radSum (fun i => fc g {i}) x) S = 0 := by
  rw [fc_sub_eq]
  interval_cases hc : S.card
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp hc
    subst hS0
    have hfc0 : fc g ∅ = 0 := by unfold fc expect chi IsBalanced at *; simp [hbal]
    rw [hfc0, fc_radSum_ne_one _ (by simp), sub_zero]
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc
    rw [fc_radSum_singleton, sub_self]

private lemma W1_eq_filter {N : ℕ} (g : (Fin N → Bool) → ℝ) :
    W1 g = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = 1), fc g S ^ 2 := by
  unfold W1
  refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin N))) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro i _ j _ h; simpa using h
  · intro S hS
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
    exact ⟨i, Finset.mem_univ i, hi.symm⟩
  · intro i _; rfl

private lemma expect_sub_radSum_sq {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbal : IsBalanced g) :
    expect (fun x => (g x - radSum (fun i => fc g {i}) x) ^ 2) =
      expect (fun x => g x ^ 2) - W1 g := by
  set b : Fin N → ℝ := fun i => fc g {i}
  set h : (Fin N → Bool) → ℝ := fun x => g x - radSum b x
  have h1 := plancherel h h
  have h2 := plancherel g g
  simp_rw [← sq] at h1 h2
  rw [h1, h2, W1_eq_filter]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin N) => S.card = 1)
    (fun S => fc h S ^ 2)]
  have hA : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = 1), fc h S ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have hc : S.card = 1 := (Finset.mem_filter.mp hS).2
    rw [fc_sub_radSum_eq_zero hbal S (by omega), sq, mul_zero]
  have hB : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), fc h S ^ 2 =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), fc g S ^ 2 := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hc : S.card ≠ 1 := (Finset.mem_filter.mp hS).2
    rw [show fc h S = fc g S - fc (radSum b) S from fc_sub_eq g (radSum b) S,
      fc_radSum_ne_one b hc, sub_zero]
  rw [hA, zero_add, hB]
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun S : Finset (Fin N) => S.card = 1) (fun S => fc g S ^ 2)).symm
  linarith

private lemma W1_le_expect_sq {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbal : IsBalanced g) :
    W1 g ≤ expect (fun x => g x ^ 2) := by
  have h0 : 0 ≤ expect (fun x => (g x - radSum (fun i => fc g {i}) x) ^ 2) :=
    expect_nonneg fun _ => sq_nonneg _
  rw [expect_sub_radSum_sq hbal] at h0
  linarith

private lemma noiseOp_radSum {N : ℕ} (ρ : ℝ) (b : Fin N → ℝ) (x : Fin N → Bool) :
    noiseOp ρ (radSum b) x = ρ * radSum b x := by
  have hfun : radSum b = fun y => ∑ i : Fin N, b i * chi {i} y := by
    funext y; simp only [radSum, chi, Finset.prod_singleton]
  rw [hfun]
  unfold noiseOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin N, ∑ y : Fin N → Bool, noiseKernel ρ x y * (b i * chi {i} y) =
      ρ * (b i * chi {i} x) := by
    intro i
    have h1 : (∑ y, noiseKernel ρ x y * (b i * chi {i} y)) = b i * noiseOp ρ (chi {i}) x := by
      unfold noiseOp; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1, noiseOp_chi, Finset.card_singleton, pow_one]
    ring
  simp_rw [hterm]

private lemma E_radSum_pow_eight_le :
    ∀ (N : ℕ) (b : Fin N → ℝ),
      expect (fun x => radSum b x ^ 8) ≤ 105 * pow_sum b 2 ^ 4 := by
  intro N
  induction N with
  | zero => intro b; unfold expect radSum pow_sum; simp
  | succ N ih =>
    intro b
    have h2 := E_radSum_pow_two N (fun i => b i.succ)
    have h4 := E_radSum_pow_four_le (fun i => b i.succ)
    have h6 := E_radSum_pow_six_le (fun i => b i.succ)
    have h8 := ih (fun i => b i.succ)
    rw [expect_radSum_pow_succ, pow_sum_succ]
    generalize hzd : radSum (fun i => b i.succ) = z at h2 h4 h6 h8 ⊢
    rw [show (fun x' => ((z x' + b 0) ^ 8 + (z x' - b 0) ^ 8) / 2) =
      (fun x' => z x' ^ 8 + 28 * b 0 ^ 2 * z x' ^ 6 + 70 * b 0 ^ 4 * z x' ^ 4 +
        28 * b 0 ^ 6 * z x' ^ 2 + b 0 ^ 8) from funext fun x' => by ring]
    simp only [expect_add, expect_smul, expect_const]
    have hs_nn : 0 ≤ pow_sum (fun i => b i.succ) 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb_nn : 0 ≤ b 0 ^ 2 := sq_nonneg _
    nlinarith [pow_nonneg hb_nn 2, pow_nonneg hb_nn 3, pow_nonneg hs_nn 2, pow_nonneg hs_nn 3]

private lemma chi_not {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Bool) :
    chi S (fun i => !x i) = (-1) ^ S.card * chi S x := by
  unfold chi
  have h : ∀ i ∈ S, (if !x i then (1 : ℝ) else -1) = -(if x i then (1 : ℝ) else -1) := by
    intro i _; cases x i <;> norm_num
  rw [Finset.prod_congr rfl h, Finset.prod_neg]

private lemma radSum_not {N : ℕ} (b : Fin N → ℝ) (x : Fin N → Bool) :
    radSum b (fun i => !x i) = -radSum b x := by
  unfold radSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hx : x i <;> simp [hx]

private lemma fc_eq_zero_of_odd {N : ℕ} {h : (Fin N → Bool) → ℝ}
    (hodd : ∀ x, h (fun i => !x i) = -h x) {S : Finset (Fin N)} (hS : Even S.card) :
    fc h S = 0 := by
  unfold fc
  have e := expect_comp_not (fun x => h x * chi S x)
  simp only [hodd, chi_not, hS.neg_one_pow, one_mul] at e
  have hneg : expect (fun x => -h x * chi S x) = -expect (fun x => h x * chi S x) := by
    have : (fun x => -h x * chi S x) = fun x => (-1) * (h x * chi S x) := funext fun x => by ring
    rw [this, expect_smul]; ring
  linarith

private lemma expect_mul_noiseOp_sq_le {N : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {g h : (Fin N → Bool) → ℝ} (hg : ∀ S : Finset (Fin N), S.card ≤ 1 → fc g S = 0)
    (hh : ∀ S : Finset (Fin N), S.card = 0 ∨ S.card = 2 → fc h S = 0) :
    expect (fun x => h x * noiseOp ρ g x) ^ 2 ≤
      ρ ^ 6 * (expect (fun x => h x ^ 2) * expect (fun x => g x ^ 2)) := by
  rw [plancherel]
  have hE_h : expect (fun x => h x ^ 2) = ∑ S : Finset (Fin N), fc h S ^ 2 := by
    have := plancherel h h; simp only [sq] at this ⊢; exact this
  have hE_g : expect (fun x => g x ^ 2) = ∑ S : Finset (Fin N), fc g S ^ 2 := by
    have := plancherel g g; simp only [sq] at this ⊢; exact this
  rw [hE_h, hE_g]
  have hpt : ∀ S : Finset (Fin N),
      |fc h S * fc (noiseOp ρ g) S| ≤ ρ ^ 3 * (|fc h S| * |fc g S|) := by
    intro S
    rw [fc_noiseOp, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ0 _)]
    rcases Nat.lt_or_ge S.card 3 with h3 | h3
    · interval_cases hc : S.card
      · rw [hg S (by omega)]; simp
      · rw [hg S (by omega)]; simp
      · rw [hh S (Or.inr hc)]; simp
    · have : ρ ^ S.card ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ0 hρ1 h3
      have h0 : 0 ≤ |fc h S| * |fc g S| := by positivity
      nlinarith
  have h1 : |∑ S, fc h S * fc (noiseOp ρ g) S| ≤ ρ ^ 3 * ∑ S, |fc h S| * |fc g S| := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => hpt S)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun S => |fc h S|) (fun S => |fc g S|)
  simp only [sq_abs] at h2
  calc (∑ S, fc h S * fc (noiseOp ρ g) S) ^ 2 = |∑ S, fc h S * fc (noiseOp ρ g) S| ^ 2 := (sq_abs _).symm
    _ ≤ (ρ ^ 3 * ∑ S, |fc h S| * |fc g S|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = ρ ^ 6 * (∑ S, |fc h S| * |fc g S|) ^ 2 := by ring
    _ ≤ ρ ^ 6 * ((∑ S, fc h S ^ 2) * ∑ S, fc g S ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma young_nat {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p q : ℕ) (hn : 0 < p + q) :
    ((p + q : ℕ) : ℝ) * (x ^ p * y ^ q) ≤ p * x ^ (p + q) + q * y ^ (p + q) := by
  have hn' : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by exact_mod_cast hn
  have hw : (p : ℝ) / ((p + q : ℕ) : ℝ) + (q : ℝ) / ((p + q : ℕ) : ℝ) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hn'.ne']; push_cast; ring
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (p : ℝ) / ((p + q : ℕ) : ℝ))
    (w₂ := (q : ℝ) / ((p + q : ℕ) : ℝ)) (p₁ := x ^ (p + q)) (p₂ := y ^ (p + q))
    (by positivity) (by positivity) (by positivity) (by positivity) hw
  have e1 : (x ^ (p + q)) ^ ((p : ℝ) / ((p + q : ℕ) : ℝ)) = x ^ p := by
    rw [← Real.rpow_natCast x (p + q), ← Real.rpow_mul hx,
      show ((p + q : ℕ) : ℝ) * ((p : ℝ) / ((p + q : ℕ) : ℝ)) = p by field_simp, Real.rpow_natCast]
  have e2 : (y ^ (p + q)) ^ ((q : ℝ) / ((p + q : ℕ) : ℝ)) = y ^ q := by
    rw [← Real.rpow_natCast y (p + q), ← Real.rpow_mul hy,
      show ((p + q : ℕ) : ℝ) * ((q : ℝ) / ((p + q : ℕ) : ℝ)) = q by field_simp, Real.rpow_natCast]
  rw [e1, e2] at h
  calc ((p + q : ℕ) : ℝ) * (x ^ p * y ^ q)
      ≤ ((p + q : ℕ) : ℝ) * ((p : ℝ) / ((p + q : ℕ) : ℝ) * x ^ (p + q) +
          (q : ℝ) / ((p + q : ℕ) : ℝ) * y ^ (p + q)) := mul_le_mul_of_nonneg_left h hn'.le
    _ = p * x ^ (p + q) + q * y ^ (p + q) := by field_simp

private lemma eq_zero_of_expect_le_zero {N : ℕ} {F : (Fin N → Bool) → ℝ}
    (hnn : ∀ x, 0 ≤ F x) (hle : expect F ≤ 0) (x : Fin N → Bool) : F x = 0 := by
  have hsum : ∑ y : Fin N → Bool, F y ≤ 0 := by
    unfold expect at hle
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    linarith [(div_le_iff₀ h2N).mp hle]
  have hsingle : F x ≤ ∑ y : Fin N → Bool, F y :=
    Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ x)
  linarith [hnn x]

private lemma expect_holder {N : ℕ} {X Y : (Fin N → Bool) → ℝ} {p q : ℕ} (hn : 0 < p + q)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : expect (fun x => |X x| ^ (p + q)) ≤ A ^ (p + q))
    (hY : expect (fun x => |Y x| ^ (p + q)) ≤ B ^ (p + q)) :
    expect (fun x => |X x| ^ p * |Y x| ^ q) ≤ A ^ p * B ^ q := by
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have h0 : expect (fun x => |X x| ^ (p + q)) ≤ 0 := by
      rw [← hA0, zero_pow hn.ne'] at hX; exact hX
    have hX0 : ∀ x, X x = 0 := fun x => by
      have := eq_zero_of_expect_le_zero (fun x => by positivity) h0 x
      exact abs_eq_zero.1 ((pow_eq_zero_iff hn.ne').1 this)
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp; simpa using hY
    · have e : ∀ x, |X x| ^ p * |Y x| ^ q = 0 := fun x => by rw [hX0 x]; simp [hp.ne']
      rw [expect_congr e, expect_const, ← hA0, zero_pow hp.ne', zero_mul]
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have h0 : expect (fun x => |Y x| ^ (p + q)) ≤ 0 := by
      rw [← hB0, zero_pow hn.ne'] at hY; exact hY
    have hY0 : ∀ x, Y x = 0 := fun x => by
      have := eq_zero_of_expect_le_zero (fun x => by positivity) h0 x
      exact abs_eq_zero.1 ((pow_eq_zero_iff hn.ne').1 this)
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simpa using hX
    · have e : ∀ x, |X x| ^ p * |Y x| ^ q = 0 := fun x => by rw [hY0 x]; simp [hq.ne']
      rw [expect_congr e, expect_const, ← hB0, zero_pow hq.ne', mul_zero]
  have hpt : ∀ x, ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) * (|X x| ^ p * |Y x| ^ q) ≤
      (p * B ^ (p + q)) * |X x| ^ (p + q) + (q * A ^ (p + q)) * |Y x| ^ (p + q) := fun x => by
    have := young_nat (mul_nonneg (abs_nonneg (X x)) hB) (mul_nonneg (abs_nonneg (Y x)) hA) p q hn
    calc ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) * (|X x| ^ p * |Y x| ^ q)
        = ((p + q : ℕ) : ℝ) * ((|X x| * B) ^ p * (|Y x| * A) ^ q) := by ring
      _ ≤ p * (|X x| * B) ^ (p + q) + q * (|Y x| * A) ^ (p + q) := this
      _ = (p * B ^ (p + q)) * |X x| ^ (p + q) + (q * A ^ (p + q)) * |Y x| ^ (p + q) := by ring
  have hE := expect_mono hpt
  rw [expect_smul, expect_add, expect_smul, expect_smul] at hE
  have h2 : (p * B ^ (p + q)) * expect (fun x => |X x| ^ (p + q)) +
      (q * A ^ (p + q)) * expect (fun x => |Y x| ^ (p + q)) ≤
      ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) * (A ^ p * B ^ q) := by
    calc _ ≤ (p * B ^ (p + q)) * A ^ (p + q) + (q * A ^ (p + q)) * B ^ (p + q) :=
          add_le_add (mul_le_mul_of_nonneg_left hX (by positivity))
            (mul_le_mul_of_nonneg_left hY (by positivity))
      _ = _ := by push_cast; ring
  have hpos : 0 < ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) := by
    have : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by exact_mod_cast hn
    positivity
  exact le_of_mul_le_mul_left (hE.trans h2) hpos

private lemma expect_mul_pow_le {N : ℕ} {X Y : (Fin N → Bool) → ℝ} {p q n : ℕ}
    (hpq : p + q = n) (hn : Even n) (hn0 : 0 < n) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : expect (fun x => X x ^ n) ≤ A ^ n) (hY : expect (fun x => Y x ^ n) ≤ B ^ n) :
    expect (fun x => X x ^ p * Y x ^ q) ≤ A ^ p * B ^ q := by
  subst hpq
  have hX' : expect (fun x => |X x| ^ (p + q)) ≤ A ^ (p + q) := by
    simpa only [hn.pow_abs] using hX
  have hY' : expect (fun x => |Y x| ^ (p + q)) ≤ B ^ (p + q) := by
    simpa only [hn.pow_abs] using hY
  calc expect (fun x => X x ^ p * Y x ^ q) ≤ expect (fun x => |X x| ^ p * |Y x| ^ q) :=
        expect_mono fun x => by rw [← abs_pow, ← abs_pow, ← abs_mul]; exact le_abs_self _
    _ ≤ A ^ p * B ^ q := expect_holder hn0 hA hB hX' hY'

private lemma expect_Lpow_mul_R_le {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbal : IsBalanced g)
    {M0 : ℝ} (hg2 : expect (fun x => g x ^ 2) ≤ M0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (k : ℕ) {D : ℝ}
    (hD : expect (fun x => radSum (fun i => fc g {i}) x ^ (2 * (2 * k + 1))) ≤ D) :
    expect (fun x => radSum (fun i => fc g {i}) x ^ (2 * k + 1) *
        noiseOp ρ (fun y => g y - radSum (fun i => fc g {i}) y) x) ≤
      ρ ^ 3 * Real.sqrt (D * (M0 - W1 g)) := by
  set L := radSum (fun i => fc g {i})
  have hpar : ∀ S : Finset (Fin N), S.card = 0 ∨ S.card = 2 →
      fc (fun x => L x ^ (2 * k + 1)) S = 0 := by
    intro S hS
    apply fc_eq_zero_of_odd
    · intro x; simp only [L, radSum_not]; exact Odd.neg_pow ⟨k, rfl⟩ _
    · rcases hS with h | h <;> rw [h]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h := expect_mul_noiseOp_sq_le hρ0 hρ1 (fun S hS => fc_sub_radSum_eq_zero hbal S (by omega)) hpar
  have hsub : expect (fun x => (g x - L x) ^ 2) ≤ M0 - W1 g := by
    rw [expect_sub_radSum_sq hbal]; linarith
  have hMW : 0 ≤ M0 - W1 g := by linarith [W1_le_expect_sq hbal]
  have e : expect (fun x => (L x ^ (2 * k + 1)) ^ 2) =
      expect (fun x => L x ^ (2 * (2 * k + 1))) :=
    expect_congr fun x => by rw [← pow_mul, mul_comm]
  rw [e] at h
  have h' : expect (fun x => L x ^ (2 * k + 1) * noiseOp ρ (fun y => g y - L y) x) ^ 2 ≤
      (ρ ^ 3) ^ 2 * (D * (M0 - W1 g)) := by
    calc _ ≤ ρ ^ 6 * (expect (fun x => L x ^ (2 * (2 * k + 1))) *
            expect (fun x => (g x - L x) ^ 2)) := h
      _ ≤ ρ ^ 6 * (D * (M0 - W1 g)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hD hsub (expect_nonneg fun _ => sq_nonneg _)
            (le_trans (expect_nonneg fun _ => Even.pow_nonneg ⟨2 * k + 1, by ring⟩ _) hD)) (by positivity)
      _ = _ := by ring
  calc _ ≤ |expect (fun x => L x ^ (2 * k + 1) * noiseOp ρ (fun y => g y - L y) x)| := le_abs_self _
    _ ≤ Real.sqrt ((ρ ^ 3) ^ 2 * (D * (M0 - W1 g))) := Real.abs_le_sqrt h'
    _ = ρ ^ 3 * Real.sqrt (D * (M0 - W1 g)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hρ0 3)]

private noncomputable def Pk2 (W M0 ρ : ℝ) : ℝ :=
  let ℓ := (3 * W ^ 2) ^ ((1 : ℝ) / 4)
  let r := 3 * ρ * Real.sqrt (M0 - W)
  3 * W ^ 2 + 4 * ρ ^ 2 * Real.sqrt (15 * W ^ 3 * (M0 - W)) +
    6 * ℓ ^ 2 * r ^ 2 + 4 * ℓ * r ^ 3 + r ^ 4

private noncomputable def Pk3 (W M0 ρ : ℝ) : ℝ :=
  let ℓ := (15 * W ^ 3) ^ ((1 : ℝ) / 6)
  let r := 5 * ρ * Real.sqrt (M0 - W)
  15 * W ^ 3 + 6 * ρ ^ 2 * Real.sqrt (945 * W ^ 5 * (M0 - W)) +
    (2781 / 2 : ℝ) * ρ ^ 2 * W ^ 2 * (M0 - W) +
    20 * ℓ ^ 3 * r ^ 3 + 15 * ℓ ^ 2 * r ^ 4 + 6 * ℓ * r ^ 5 + r ^ 6

private lemma moments_u_four_bounded {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbal : IsBalanced g)
    {M0 : ℝ} (hg2 : expect (fun x => g x ^ 2) ≤ M0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : 3 * ρ ^ 2 ≤ 1) :
    expect (fun x => noiseOp ρ g x ^ 4) ≤ ρ ^ 4 * Pk2 (W1 g) M0 ρ := by
  set b : Fin N → ℝ := fun i => fc g {i}
  set L := radSum b
  set W := W1 g
  set h : (Fin N → Bool) → ℝ := fun y => g y - L y
  set R := noiseOp ρ h
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hWM : W ≤ M0 := (W1_le_expect_sq hbal).trans hg2
  have hL4 : expect (fun x => L x ^ 4) ≤ 3 * W ^ 2 := by
    simpa [W, W1, pow_sum] using E_radSum_pow_four_le b
  have hD : expect (fun x => L x ^ (2 * (2 * 1 + 1))) ≤ 15 * W ^ 3 := by
    simpa [W, W1, pow_sum] using E_radSum_pow_six_le b
  have hρ1' : ρ ≤ 1 := by nlinarith
  have hj1 := expect_Lpow_mul_R_le hbal hg2 hρ0 hρ1' 1 hD
  have hu : ∀ x, noiseOp ρ g x = ρ * L x + R x := fun x => by
    calc noiseOp ρ g x = noiseOp ρ (fun y => L y + h y) x := by
          congr 1; funext y; simp only [h]; ring
      _ = noiseOp ρ L x + noiseOp ρ h x := noiseOp_add ρ _ _ x
      _ = ρ * L x + R x := by rw [noiseOp_radSum]
  set r := 3 * ρ * Real.sqrt (M0 - W)
  have hsub : expect (fun x => h x ^ 2) ≤ M0 - W := by
    rw [expect_sub_radSum_sq hbal]; linarith
  have hR4 : expect (fun x => R x ^ 4) ≤ (ρ * r) ^ 4 := by
    have h4 := hypercontractive_four_level hρ1 2 h (fun S hS => fc_sub_radSum_eq_zero hbal S hS)
    have hs : Real.sqrt (M0 - W) ^ 2 = M0 - W := Real.sq_sqrt (by linarith)
    calc expect (fun x => R x ^ 4)
        ≤ (3 * ρ ^ 2) ^ (2 * 2) * expect (fun x => h x ^ 2) ^ 2 := h4
      _ ≤ (3 * ρ ^ 2) ^ (2 * 2) * (M0 - W) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (expect_nonneg fun _ => sq_nonneg _) hsub 2)
            (by positivity)
      _ = (ρ * r) ^ 4 := by
          rw [show (ρ * (3 * ρ * Real.sqrt (M0 - W))) ^ 4 =
            (3 * ρ ^ 2) ^ (2 * 2) * (Real.sqrt (M0 - W) ^ 2) ^ 2 by ring, hs]
  have hE2 : 0 ≤ 3 * W ^ 2 := by positivity
  set ℓ := (3 * W ^ 2) ^ ((1 : ℝ) / 4)
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg hE2 _
  have hℓ4 : ℓ ^ 4 = 3 * W ^ 2 := by
    dsimp [ℓ]; rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hE2 (by norm_num)
  have hL4' : expect (fun x => L x ^ 4) ≤ ℓ ^ 4 := by rw [hℓ4]; exact hL4
  have hBr : 0 ≤ ρ * r := by positivity
  have hj2 : expect (fun x => L x ^ 2 * R x ^ 2) ≤ ℓ ^ 2 * (ρ * r) ^ 2 :=
    expect_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL4' hR4
  have hj3 : expect (fun x => L x ^ 1 * R x ^ 3) ≤ ℓ ^ 1 * (ρ * r) ^ 3 :=
    expect_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL4' hR4
  have hexp : ∀ x, noiseOp ρ g x ^ 4 = ρ ^ 4 * L x ^ 4 + 4 * ρ ^ 3 * (L x ^ (2 * 1 + 1) * R x) +
      6 * ρ ^ 2 * (L x ^ 2 * R x ^ 2) + 4 * ρ * (L x ^ 1 * R x ^ 3) + R x ^ 4 := fun x => by
    rw [hu x]; ring
  rw [expect_congr hexp, expect_add, expect_add, expect_add, expect_add,
    expect_smul, expect_smul, expect_smul, expect_smul]
  unfold Pk2
  calc ρ ^ 4 * expect (fun x => L x ^ 4) +
        4 * ρ ^ 3 * expect (fun x => L x ^ (2 * 1 + 1) * R x) +
        6 * ρ ^ 2 * expect (fun x => L x ^ 2 * R x ^ 2) +
        4 * ρ * expect (fun x => L x ^ 1 * R x ^ 3) + expect (fun x => R x ^ 4)
      ≤ ρ ^ 4 * (3 * W ^ 2) + 4 * ρ ^ 3 * (ρ ^ 3 * Real.sqrt (15 * W ^ 3 * (M0 - W))) +
        6 * ρ ^ 2 * (ℓ ^ 2 * (ρ * r) ^ 2) + 4 * ρ * (ℓ ^ 1 * (ρ * r) ^ 3) + (ρ * r) ^ 4 := by
          gcongr
    _ = ρ ^ 4 * (3 * W ^ 2 + 4 * ρ ^ 2 * Real.sqrt (15 * W ^ 3 * (M0 - W)) +
          6 * ℓ ^ 2 * r ^ 2 + 4 * ℓ * r ^ 3 + r ^ 4) := by ring

private lemma moments_u_six_bounded {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbal : IsBalanced g)
    {M0 : ℝ} (hg2 : expect (fun x => g x ^ 2) ≤ M0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : 5 * ρ ^ 2 ≤ 1) :
    expect (fun x => noiseOp ρ g x ^ 6) ≤ ρ ^ 6 * Pk3 (W1 g) M0 ρ := by
  set b : Fin N → ℝ := fun i => fc g {i}
  set L := radSum b
  set W := W1 g
  set h : (Fin N → Bool) → ℝ := fun y => g y - L y
  set R := noiseOp ρ h
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hWM : W ≤ M0 := (W1_le_expect_sq hbal).trans hg2
  have hL6 : expect (fun x => L x ^ 6) ≤ 15 * W ^ 3 := by
    simpa [W, W1, pow_sum] using E_radSum_pow_six_le b
  have hL8 : expect (fun x => L x ^ 8) ≤ 105 * W ^ 4 := by
    simpa [W, W1, pow_sum] using E_radSum_pow_eight_le N b
  have hD : expect (fun x => L x ^ (2 * (2 * 2 + 1))) ≤ 945 * W ^ 5 := by
    simpa [W, W1, pow_sum] using E_radSum_pow_ten_le b
  have hρ1' : ρ ≤ 1 := by nlinarith
  have hρ4_1 : 3 * ρ ^ 2 ≤ 1 := by linarith
  have hj1 := expect_Lpow_mul_R_le hbal hg2 hρ0 hρ1' 2 hD
  have hu : ∀ x, noiseOp ρ g x = ρ * L x + R x := fun x => by
    calc noiseOp ρ g x = noiseOp ρ (fun y => L y + h y) x := by
          congr 1; funext y; simp only [h]; ring
      _ = noiseOp ρ L x + noiseOp ρ h x := noiseOp_add ρ _ _ x
      _ = ρ * L x + R x := by rw [noiseOp_radSum]
  set r := 5 * ρ * Real.sqrt (M0 - W)
  have hsub : expect (fun x => h x ^ 2) ≤ M0 - W := by
    rw [expect_sub_radSum_sq hbal]; linarith
  have hR4 : expect (fun x => R x ^ 4) ≤ (9 * ρ ^ 4 * (M0 - W)) ^ 2 := by
    have h4 := hypercontractive_four_level hρ4_1 2 h (fun S hS => fc_sub_radSum_eq_zero hbal S hS)
    calc expect (fun x => R x ^ 4)
        ≤ (3 * ρ ^ 2) ^ (2 * 2) * expect (fun x => h x ^ 2) ^ 2 := h4
      _ ≤ (3 * ρ ^ 2) ^ (2 * 2) * (M0 - W) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (expect_nonneg fun _ => sq_nonneg _) hsub 2)
            (by positivity)
      _ = (9 * ρ ^ 4 * (M0 - W)) ^ 2 := by ring
  have hR6 : expect (fun x => R x ^ 6) ≤ (ρ * r) ^ 6 := by
    have h6 := hypercontractive_six_level hρ1 2 h (fun S hS => fc_sub_radSum_eq_zero hbal S hS)
    have hs : Real.sqrt (M0 - W) ^ 2 = M0 - W := Real.sq_sqrt (by linarith)
    calc expect (fun x => R x ^ 6)
        ≤ (5 * ρ ^ 2) ^ (3 * 2) * expect (fun x => h x ^ 2) ^ 3 := h6
      _ ≤ (5 * ρ ^ 2) ^ (3 * 2) * (M0 - W) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (expect_nonneg fun _ => sq_nonneg _) hsub 3)
            (by positivity)
      _ = (ρ * r) ^ 6 := by
          rw [show (ρ * (5 * ρ * Real.sqrt (M0 - W))) ^ 6 =
            (5 * ρ ^ 2) ^ (3 * 2) * (Real.sqrt (M0 - W) ^ 2) ^ 3 by ring, hs]
  have hj2 : expect (fun x => L x ^ 4 * R x ^ 2) ≤ (927 / 10 : ℝ) * ρ ^ 4 * W ^ 2 * (M0 - W) := by
    have hcs := expect_sq_cs (fun x => L x ^ 2) R
    have heq : (fun x => (L x ^ 2) ^ 2 * R x ^ 2) = fun x => L x ^ 4 * R x ^ 2 := by
      funext x; ring
    have heq8 : (fun x => (L x ^ 2) ^ 4) = fun x => L x ^ 8 := by
      funext x; ring
    rw [heq, heq8] at hcs
    have hL8' : expect (fun x => L x ^ 8) ≤ ((103 / 10 : ℝ) * W ^ 2) ^ 2 := by
      have h1 : 105 * W ^ 4 ≤ ((103 / 10 : ℝ) * W ^ 2) ^ 2 := by
        have : 0 ≤ W ^ 4 := by positivity
        linarith [show ((103 / 10 : ℝ) * W ^ 2) ^ 2 = (10609 / 100 : ℝ) * W ^ 4 by ring]
      exact hL8.trans h1
    have hsq : expect (fun x => L x ^ 4 * R x ^ 2) ^ 2 ≤
        ((927 / 10 : ℝ) * ρ ^ 4 * W ^ 2 * (M0 - W)) ^ 2 := by
      calc expect (fun x => L x ^ 4 * R x ^ 2) ^ 2
          ≤ expect (fun x => L x ^ 8) * expect (fun x => R x ^ 4) := hcs
        _ ≤ ((103 / 10 : ℝ) * W ^ 2) ^ 2 * (9 * ρ ^ 4 * (M0 - W)) ^ 2 :=
            mul_le_mul hL8' hR4 (expect_nonneg fun _ => by positivity) (by positivity)
        _ = ((927 / 10 : ℝ) * ρ ^ 4 * W ^ 2 * (M0 - W)) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hE3 : 0 ≤ 15 * W ^ 3 := by positivity
  set ℓ := (15 * W ^ 3) ^ ((1 : ℝ) / 6)
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg hE3 _
  have hℓ6 : ℓ ^ 6 = 15 * W ^ 3 := by
    dsimp [ℓ]; rw [show (1 : ℝ) / 6 = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hE3 (by norm_num)
  have hL6' : expect (fun x => L x ^ 6) ≤ ℓ ^ 6 := by rw [hℓ6]; exact hL6
  have hBr : 0 ≤ ρ * r := by positivity
  have hj3 : expect (fun x => L x ^ 3 * R x ^ 3) ≤ ℓ ^ 3 * (ρ * r) ^ 3 :=
    expect_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hj4 : expect (fun x => L x ^ 2 * R x ^ 4) ≤ ℓ ^ 2 * (ρ * r) ^ 4 :=
    expect_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hj5 : expect (fun x => L x ^ 1 * R x ^ 5) ≤ ℓ ^ 1 * (ρ * r) ^ 5 :=
    expect_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hexp : ∀ x, noiseOp ρ g x ^ 6 = ρ ^ 6 * L x ^ 6 + 6 * ρ ^ 5 * (L x ^ (2 * 2 + 1) * R x) +
      15 * ρ ^ 4 * (L x ^ 4 * R x ^ 2) + 20 * ρ ^ 3 * (L x ^ 3 * R x ^ 3) +
      15 * ρ ^ 2 * (L x ^ 2 * R x ^ 4) + 6 * ρ * (L x ^ 1 * R x ^ 5) + R x ^ 6 := fun x => by
    rw [hu x]; ring
  rw [expect_congr hexp, expect_add, expect_add, expect_add, expect_add, expect_add, expect_add,
    expect_smul, expect_smul, expect_smul, expect_smul, expect_smul, expect_smul]
  unfold Pk3
  calc ρ ^ 6 * expect (fun x => L x ^ 6) +
        6 * ρ ^ 5 * expect (fun x => L x ^ (2 * 2 + 1) * R x) +
        15 * ρ ^ 4 * expect (fun x => L x ^ 4 * R x ^ 2) +
        20 * ρ ^ 3 * expect (fun x => L x ^ 3 * R x ^ 3) +
        15 * ρ ^ 2 * expect (fun x => L x ^ 2 * R x ^ 4) +
        6 * ρ * expect (fun x => L x ^ 1 * R x ^ 5) + expect (fun x => R x ^ 6)
      ≤ ρ ^ 6 * (15 * W ^ 3) + 6 * ρ ^ 5 * (ρ ^ 3 * Real.sqrt (945 * W ^ 5 * (M0 - W))) +
        15 * ρ ^ 4 * ((927 / 10 : ℝ) * ρ ^ 4 * W ^ 2 * (M0 - W)) +
        20 * ρ ^ 3 * (ℓ ^ 3 * (ρ * r) ^ 3) + 15 * ρ ^ 2 * (ℓ ^ 2 * (ρ * r) ^ 4) +
        6 * ρ * (ℓ ^ 1 * (ρ * r) ^ 5) + (ρ * r) ^ 6 := by gcongr
    _ = ρ ^ 6 * (15 * W ^ 3 + 6 * ρ ^ 2 * Real.sqrt (945 * W ^ 5 * (M0 - W)) +
          (2781 / 2 : ℝ) * ρ ^ 2 * W ^ 2 * (M0 - W) +
          20 * ℓ ^ 3 * r ^ 3 + 15 * ℓ ^ 2 * r ^ 4 + 6 * ℓ * r ^ 5 + r ^ 6) := by ring

/-! ## Piece 3 (`W1 f ≤ 77/100`) -/

private lemma expect_sq_noiseOp_le_deg {N : ℕ} {g : (Fin N → Bool) → ℝ} {M0 r : ℝ}
    (hbal : IsBalanced g) (hg2 : expect (fun x => g x ^ 2) ≤ M0) (hr1 : r ^ 2 ≤ 1) :
    expect (fun x => (noiseOp r g x) ^ 2) ≤ r ^ 2 * W1 g + r ^ 4 * (M0 - W1 g) := by
  rw [expect_sq_noiseOp]
  have hfc0 : fc g ∅ = 0 := by unfold fc expect chi IsBalanced at *; simp [hbal]
  have hW1_eq := W1_eq_filter g
  have hsplit : ∑ S : Finset (Fin N), r ^ (2 * S.card) * fc g S ^ 2 =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = 1), r ^ (2 * S.card) * fc g S ^ 2 +
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), r ^ (2 * S.card) * fc g S ^ 2 := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have h1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = 1), r ^ (2 * S.card) * fc g S ^ 2 =
      r ^ 2 * W1 g := by
    rw [hW1_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(Finset.mem_filter.mp hS).2, mul_one]
  have h2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), r ^ (2 * S.card) * fc g S ^ 2 ≤
      r ^ 4 * (M0 - W1 g) := by
    have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1),
        r ^ (2 * S.card) * fc g S ^ 2 ≤ r ^ 4 * fc g S ^ 2 := by
      intro S hS
      by_cases hS0 : S = ∅
      · subst hS0; simp [hfc0]
      · have hcard : 2 ≤ S.card := by
          have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
          have hne := (Finset.mem_filter.mp hS).2
          omega
        have hpow : r ^ (2 * S.card) ≤ r ^ 4 := by
          have hsq : (r ^ 2) ^ S.card ≤ (r ^ 2) ^ 2 := pow_le_pow_of_le_one (sq_nonneg r) hr1 hcard
          rw [show r ^ (2 * S.card) = (r ^ 2) ^ S.card by rw [← pow_mul],
            show r ^ 4 = (r ^ 2) ^ 2 by ring]
          exact hsq
        exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    have hsum_rest : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), fc g S ^ 2 ≤
        M0 - W1 g := by
      have hp : ∑ S : Finset (Fin N), fc g S ^ 2 ≤ M0 := by
        have := plancherel g g; simp_rw [← sq] at this; linarith
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin N) => S.card = 1)
        (fun S => fc g S ^ 2), ← hW1_eq] at hp
      linarith
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), r ^ (2 * S.card) * fc g S ^ 2
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), r ^ 4 * fc g S ^ 2 :=
          Finset.sum_le_sum hterm
      _ = r ^ 4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), fc g S ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ r ^ 4 * (M0 - W1 g) := mul_le_mul_of_nonneg_left hsum_rest (by positivity)
  rw [hsplit, h1]
  linarith

private lemma expect_sq_le_one {N : ℕ} {f : (Fin N → Bool) → ℝ} (hbdd : IsBounded f) :
    expect (fun x => f x ^ 2) ≤ 1 := by
  calc expect (fun x => f x ^ 2) ≤ expect (fun _ => (1 : ℝ)) :=
        expect_mono fun x => by have := abs_le.mp (hbdd x); nlinarith
    _ = 1 := expect_const 1

private lemma Pk2_nonneg {W M0 ρ : ℝ} (hW : 0 ≤ W) (hWM : W ≤ M0) (hρ : 0 ≤ ρ) :
    0 ≤ Pk2 W M0 ρ := by
  unfold Pk2
  have hℓ : 0 ≤ (3 * W ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
  have hr : 0 ≤ 3 * ρ * Real.sqrt (M0 - W) := by positivity
  positivity

private lemma Pk2_mono_rho {W M0 ρ ρ' : ℝ} (hW : 0 ≤ W) (hWM : W ≤ M0) (hρ : 0 ≤ ρ) (hρρ' : ρ ≤ ρ') :
    Pk2 W M0 ρ ≤ Pk2 W M0 ρ' := by
  unfold Pk2
  dsimp only
  have hℓ : 0 ≤ (3 * W ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
  have hs : 0 ≤ Real.sqrt (M0 - W) := Real.sqrt_nonneg _
  have hS : 0 ≤ Real.sqrt (15 * W ^ 3 * (M0 - W)) := Real.sqrt_nonneg _
  gcongr

private lemma Pk3_nonneg {W M0 ρ : ℝ} (hW : 0 ≤ W) (hWM : W ≤ M0) (hρ : 0 ≤ ρ) :
    0 ≤ Pk3 W M0 ρ := by
  unfold Pk3
  have hℓ : 0 ≤ (15 * W ^ 3) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (by positivity) _
  have hr : 0 ≤ 5 * ρ * Real.sqrt (M0 - W) := by positivity
  have hMW : 0 ≤ M0 - W := by linarith
  positivity

private lemma Pk3_mono_rho {W M0 ρ ρ' : ℝ} (hW : 0 ≤ W) (hWM : W ≤ M0) (hρ : 0 ≤ ρ) (hρρ' : ρ ≤ ρ') :
    Pk3 W M0 ρ ≤ Pk3 W M0 ρ' := by
  unfold Pk3
  dsimp only
  have hℓ : 0 ≤ (15 * W ^ 3) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (by positivity) _
  have hs : 0 ≤ Real.sqrt (M0 - W) := Real.sqrt_nonneg _
  have hS : 0 ≤ Real.sqrt (945 * W ^ 5 * (M0 - W)) := Real.sqrt_nonneg _
  have hMW : 0 ≤ M0 - W := by linarith
  gcongr

private lemma Pk2_box_le {W W_lo W_hi L2 R2 S2 : ℝ}
    (h0 : 0 ≤ W_lo) (hlo : W_lo ≤ W) (hhi : W ≤ W_hi) (h1 : W_hi ≤ 1)
    (hL2_nn : 0 ≤ L2) (hL2 : 3 * W_hi ^ 2 ≤ L2 ^ 4)
    (hR2_nn : 0 ≤ R2) (hR2 : (9 / 16 : ℝ) * (1 - W_lo) ≤ R2 ^ 2)
    (hS2_nn : 0 ≤ S2) (hS2 : 15 * W_hi ^ 3 * (1 - W_lo) ≤ S2 ^ 2) :
    Pk2 W 1 (1 / 4) ≤ 3 * W_hi ^ 2 + 1 / 4 * S2 + 6 * L2 ^ 2 * R2 ^ 2 + 4 * L2 * R2 ^ 3 + R2 ^ 4 := by
  have hW0 : 0 ≤ W := by linarith
  have hW1 : W ≤ 1 := by linarith
  have h1W : 1 - W ≤ 1 - W_lo := by linarith
  have hW3 : W ^ 3 ≤ W_hi ^ 3 := pow_le_pow_left₀ hW0 hhi 3
  have hW2 : W ^ 2 ≤ W_hi ^ 2 := pow_le_pow_left₀ hW0 hhi 2
  have hℓ : (3 * W ^ 2) ^ ((1 : ℝ) / 4) ≤ L2 := by
    have hnn : 0 ≤ (3 * W ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
    have hp4 : ((3 * W ^ 2) ^ ((1 : ℝ) / 4)) ^ 4 = 3 * W ^ 2 := by
      rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
    exact (pow_le_pow_iff_left₀ hnn hL2_nn (by norm_num : 4 ≠ 0)).mp (by rw [hp4]; linarith)
  have hr : 3 * (1 / 4 : ℝ) * Real.sqrt (1 - W) ≤ R2 := by
    have hsq : (3 * (1 / 4 : ℝ) * Real.sqrt (1 - W)) ^ 2 ≤ R2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    exact le_of_sq_le_sq hsq hR2_nn
  have hs : Real.sqrt (15 * W ^ 3 * (1 - W)) ≤ S2 := by
    refine Real.sqrt_le_iff.mpr ⟨hS2_nn, ?_⟩
    have h15 : 15 * W ^ 3 * (1 - W) ≤ 15 * W_hi ^ 3 * (1 - W_lo) := by
      have : 0 ≤ 1 - W := by linarith
      nlinarith [pow_nonneg hW0 3]
    linarith
  unfold Pk2
  have hℓ0 : 0 ≤ (3 * W ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
  have hr0 : 0 ≤ 3 * (1 / 4 : ℝ) * Real.sqrt (1 - W) := by positivity
  calc 3 * W ^ 2 + 4 * (1 / 4 : ℝ) ^ 2 * Real.sqrt (15 * W ^ 3 * (1 - W)) +
        6 * ((3 * W ^ 2) ^ ((1 : ℝ) / 4)) ^ 2 * (3 * (1 / 4 : ℝ) * Real.sqrt (1 - W)) ^ 2 +
        4 * (3 * W ^ 2) ^ ((1 : ℝ) / 4) * (3 * (1 / 4 : ℝ) * Real.sqrt (1 - W)) ^ 3 +
        (3 * (1 / 4 : ℝ) * Real.sqrt (1 - W)) ^ 4
      ≤ 3 * W_hi ^ 2 + 4 * (1 / 4 : ℝ) ^ 2 * S2 +
        6 * L2 ^ 2 * R2 ^ 2 + 4 * L2 * R2 ^ 3 + R2 ^ 4 := by gcongr
    _ = 3 * W_hi ^ 2 + 1 / 4 * S2 + 6 * L2 ^ 2 * R2 ^ 2 + 4 * L2 * R2 ^ 3 + R2 ^ 4 := by ring

private lemma Pk3_box_le {W W_lo W_hi L3 R3 S3 : ℝ}
    (h0 : 0 ≤ W_lo) (hlo : W_lo ≤ W) (hhi : W ≤ W_hi) (h1 : W_hi ≤ 1)
    (hL3_nn : 0 ≤ L3) (hL3 : 15 * W_hi ^ 3 ≤ L3 ^ 6)
    (hR3_nn : 0 ≤ R3) (hR3 : (25 / 16 : ℝ) * (1 - W_lo) ≤ R3 ^ 2)
    (hS3_nn : 0 ≤ S3) (hS3 : 945 * W_hi ^ 5 * (1 - W_lo) ≤ S3 ^ 2) :
    Pk3 W 1 (1 / 4) ≤ 15 * W_hi ^ 3 + 3 / 8 * S3 +
      (2781 / 32 : ℝ) * W_hi ^ 2 * (1 - W_lo) +
      20 * L3 ^ 3 * R3 ^ 3 + 15 * L3 ^ 2 * R3 ^ 4 + 6 * L3 * R3 ^ 5 + R3 ^ 6 := by
  have hW0 : 0 ≤ W := by linarith
  have hW1 : W ≤ 1 := by linarith
  have h1W : 1 - W ≤ 1 - W_lo := by linarith
  have hW2 : W ^ 2 ≤ W_hi ^ 2 := pow_le_pow_left₀ hW0 hhi 2
  have hW3 : W ^ 3 ≤ W_hi ^ 3 := pow_le_pow_left₀ hW0 hhi 3
  have hW5 : W ^ 5 ≤ W_hi ^ 5 := pow_le_pow_left₀ hW0 hhi 5
  have hℓ : (15 * W ^ 3) ^ ((1 : ℝ) / 6) ≤ L3 := by
    have hnn : 0 ≤ (15 * W ^ 3) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (by positivity) _
    have hp6 : ((15 * W ^ 3) ^ ((1 : ℝ) / 6)) ^ 6 = 15 * W ^ 3 := by
      rw [show (1 : ℝ) / 6 = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
    exact (pow_le_pow_iff_left₀ hnn hL3_nn (by norm_num : 6 ≠ 0)).mp (by rw [hp6]; linarith)
  have hr : 5 * (1 / 4 : ℝ) * Real.sqrt (1 - W) ≤ R3 := by
    have hsq : (5 * (1 / 4 : ℝ) * Real.sqrt (1 - W)) ^ 2 ≤ R3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    exact le_of_sq_le_sq hsq hR3_nn
  have hs : Real.sqrt (945 * W ^ 5 * (1 - W)) ≤ S3 := by
    refine Real.sqrt_le_iff.mpr ⟨hS3_nn, ?_⟩
    have h945 : 945 * W ^ 5 * (1 - W) ≤ 945 * W_hi ^ 5 * (1 - W_lo) := by
      have : 0 ≤ 1 - W := by linarith
      nlinarith [pow_nonneg hW0 5]
    linarith
  have hj2 : (2781 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 * W ^ 2 * (1 - W) ≤
      (2781 / 32 : ℝ) * W_hi ^ 2 * (1 - W_lo) := by
    have : 0 ≤ 1 - W := by linarith
    have : W ^ 2 * (1 - W) ≤ W_hi ^ 2 * (1 - W_lo) := by nlinarith [sq_nonneg W]
    linarith
  unfold Pk3
  have hℓ0 : 0 ≤ (15 * W ^ 3) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (by positivity) _
  have hr0 : 0 ≤ 5 * (1 / 4 : ℝ) * Real.sqrt (1 - W) := by positivity
  calc 15 * W ^ 3 + 6 * (1 / 4 : ℝ) ^ 2 * Real.sqrt (945 * W ^ 5 * (1 - W)) +
        (2781 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 * W ^ 2 * (1 - W) +
        20 * ((15 * W ^ 3) ^ ((1 : ℝ) / 6)) ^ 3 * (5 * (1 / 4 : ℝ) * Real.sqrt (1 - W)) ^ 3 +
        15 * ((15 * W ^ 3) ^ ((1 : ℝ) / 6)) ^ 2 * (5 * (1 / 4 : ℝ) * Real.sqrt (1 - W)) ^ 4 +
        6 * (15 * W ^ 3) ^ ((1 : ℝ) / 6) * (5 * (1 / 4 : ℝ) * Real.sqrt (1 - W)) ^ 5 +
        (5 * (1 / 4 : ℝ) * Real.sqrt (1 - W)) ^ 6
      ≤ 15 * W_hi ^ 3 + 6 * (1 / 4 : ℝ) ^ 2 * S3 +
        (2781 / 32 : ℝ) * W_hi ^ 2 * (1 - W_lo) +
        20 * L3 ^ 3 * R3 ^ 3 + 15 * L3 ^ 2 * R3 ^ 4 + 6 * L3 * R3 ^ 5 + R3 ^ 6 := by gcongr
    _ = 15 * W_hi ^ 3 + 3 / 8 * S3 + (2781 / 32 : ℝ) * W_hi ^ 2 * (1 - W_lo) +
        20 * L3 ^ 3 * R3 ^ 3 + 15 * L3 ^ 2 * R3 ^ 4 + 6 * L3 * R3 ^ 5 + R3 ^ 6 := by ring

private lemma piece3_from_bounds {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hbdd : IsBounded f) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    {W_hi P2_ub P3_ub : ℝ} (hWhi : W1 f ≤ W_hi) (hWhi1 : W_hi ≤ 1)
    (hP2_le : Pk2 (W1 f) 1 (1 / 4) ≤ P2_ub) (hP3_le : Pk3 (W1 f) 1 (1 / 4) ≤ P3_ub)
    (hG : 0 < (1 / 8 : ℝ) * (1 - W_hi) * (1 - 1 / 16) +
      (5 / 128 : ℝ) * (1 / 16 : ℝ) * min 0 (1 - P2_ub) +
      (21 / 1024 : ℝ) * (1 / 256 : ℝ) * min 0 (1 - P3_ub) -
      (1 - 7071067 / 10 ^ 7 - 1 / 8 - 5 / 128 - 21 / 1024 : ℝ) * (1 / 256 : ℝ) * P3_ub) :
    0 < deficit ρ f := by
  have hρabs : |ρ| ≤ 1 := by rw [abs_of_pos hρ0]; linarith
  have hu : ∀ x, |noiseOp ρ f x| ≤ 1 := fun x => abs_noiseOp_le_one hρabs hbdd x
  have hf2 : expect (fun x => f x ^ 2) ≤ 1 := expect_sq_le_one hbdd
  have hρ2_1 : ρ ^ 2 ≤ 1 := by nlinarith
  have hρ4_1 : 3 * ρ ^ 2 ≤ 1 := by nlinarith
  have hρ6_1 : 5 * ρ ^ 2 ≤ 1 := by nlinarith
  have hm2 := expect_sq_noiseOp_le_deg hbal hf2 hρ2_1 (r := ρ)
  have hm4 := moments_u_four_bounded hbal hf2 hρ0.le hρ4_1
  have hm6 := moments_u_six_bounded hbal hf2 hρ0.le hρ6_1
  set W := W1 f
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW1 : W ≤ 1 := (W1_le_expect_sq hbal).trans hf2
  have hP2_mono : Pk2 W 1 ρ ≤ Pk2 W 1 (1 / 4) := Pk2_mono_rho hW0 hW1 hρ0.le hρ1
  have hP3_mono : Pk3 W 1 ρ ≤ Pk3 W 1 (1 / 4) := Pk3_mono_rho hW0 hW1 hρ0.le hρ1
  have hP3_nn : 0 ≤ Pk3 W 1 (1 / 4) := Pk3_nonneg hW0 hW1 (by norm_num)
  have hP3_ub_nn : 0 ≤ P3_ub := hP3_nn.trans hP3_le
  have hE4 : expect (fun x => noiseOp ρ f x ^ 4) ≤ ρ ^ 4 * P2_ub :=
    hm4.trans (mul_le_mul_of_nonneg_left (hP2_mono.trans hP2_le) (by positivity))
  have hE6 : expect (fun x => noiseOp ρ f x ^ 6) ≤ ρ ^ 6 * P3_ub :=
    hm6.trans (mul_le_mul_of_nonneg_left (hP3_mono.trans hP3_le) (by positivity))
  have hφρ := phi_ge_partial (x := ρ) hρabs
  have hφu : expect (fun x => phi (noiseOp ρ f x)) ≤
      (1 / 8 : ℝ) * expect (fun x => noiseOp ρ f x ^ 2) +
      (5 / 128 : ℝ) * expect (fun x => noiseOp ρ f x ^ 4) +
      ((21 / 1024 : ℝ) + tau3) * expect (fun x => noiseOp ρ f x ^ 6) := by
    have h := expect_mono (fun x => phi_le_partial_add_tail (hu x))
    rw [expect_add, expect_add, expect_smul, expect_smul, expect_smul] at h
    exact h
  obtain ⟨htau0, htauU⟩ := tau3_bounds
  set tauU : ℝ := 1 - 7071067 / 10 ^ 7 - 1 / 8 - 5 / 128 - 21 / 1024
  have htauU_nn : 0 ≤ tauU := le_trans htau0 htauU
  have hρ2 : ρ ^ 2 ≤ 1 / 16 := by nlinarith
  have hρ4 : ρ ^ 4 ≤ ρ ^ 2 / 16 := by nlinarith
  have hρ6 : ρ ^ 6 ≤ ρ ^ 2 / 256 := by nlinarith
  have k1 : ρ ^ 2 * (1 - W_hi) * (1 - 1 / 16) ≤ ρ ^ 2 - expect (fun x => noiseOp ρ f x ^ 2) := by
    have h1 : ρ ^ 2 * (1 - W) * (1 - ρ ^ 2) ≤ ρ ^ 2 - expect (fun x => noiseOp ρ f x ^ 2) := by
      linarith
    have h2 : ρ ^ 2 * (1 - W_hi) * (1 - 1 / 16) ≤ ρ ^ 2 * (1 - W) * (1 - ρ ^ 2) := by
      have : 0 ≤ 1 - W_hi := by linarith
      have : 0 ≤ 1 - 1 / 16 := by norm_num
      have : 0 ≤ ρ ^ 2 := sq_nonneg ρ
      nlinarith
    linarith
  set m2 := min 0 (1 - P2_ub)
  set m3 := min 0 (1 - P3_ub)
  have hm2a : m2 ≤ 0 := min_le_left _ _
  have hm2b : m2 ≤ 1 - P2_ub := min_le_right _ _
  have hm3a : m3 ≤ 0 := min_le_left _ _
  have hm3b : m3 ≤ 1 - P3_ub := min_le_right _ _
  have k2 : ρ ^ 2 * (1 / 16 : ℝ) * m2 ≤ ρ ^ 4 - expect (fun x => noiseOp ρ f x ^ 4) := by
    have h1 : ρ ^ 4 * m2 ≤ ρ ^ 4 * (1 - P2_ub) := mul_le_mul_of_nonneg_left hm2b (by positivity)
    have h2 : ρ ^ 2 / 16 * m2 ≤ ρ ^ 4 * m2 := mul_le_mul_of_nonpos_right hρ4 hm2a
    linarith
  have k3 : ρ ^ 2 * (1 / 256 : ℝ) * m3 ≤ ρ ^ 6 - expect (fun x => noiseOp ρ f x ^ 6) := by
    have h1 : ρ ^ 6 * m3 ≤ ρ ^ 6 * (1 - P3_ub) := mul_le_mul_of_nonneg_left hm3b (by positivity)
    have h2 : ρ ^ 2 / 256 * m3 ≤ ρ ^ 6 * m3 := mul_le_mul_of_nonpos_right hρ6 hm3a
    linarith
  have kt : tau3 * expect (fun x => noiseOp ρ f x ^ 6) ≤ ρ ^ 2 * (tauU * (1 / 256 : ℝ) * P3_ub) := by
    have t1 : tau3 * expect (fun x => noiseOp ρ f x ^ 6) ≤ tau3 * (ρ ^ 6 * P3_ub) :=
      mul_le_mul_of_nonneg_left hE6 htau0
    have t2 : tau3 * (ρ ^ 6 * P3_ub) ≤ tauU * (ρ ^ 6 * P3_ub) :=
      mul_le_mul_of_nonneg_right htauU (by positivity)
    have t3 : tauU * (ρ ^ 6 * P3_ub) ≤ tauU * (ρ ^ 2 / 256 * P3_ub) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ6 hP3_ub_nn) htauU_nn
    calc tau3 * expect (fun x => noiseOp ρ f x ^ 6)
        ≤ tauU * (ρ ^ 2 / 256 * P3_ub) := t1.trans (t2.trans t3)
      _ = ρ ^ 2 * (tauU * (1 / 256 : ℝ) * P3_ub) := by ring
  have hphi_gap : 0 < phi ρ - expect (fun x => phi (noiseOp ρ f x)) := by
    have hmul : 0 < ρ ^ 2 * ((1 / 8 : ℝ) * (1 - W_hi) * (1 - 1 / 16) +
        (5 / 128 : ℝ) * (1 / 16 : ℝ) * m2 + (21 / 1024 : ℝ) * (1 / 256 : ℝ) * m3 -
        tauU * (1 / 256 : ℝ) * P3_ub) :=
      mul_pos (sq_pos_of_pos hρ0) hG
    linarith
  have hEphi : expect (fun x => phi (noiseOp ρ f x)) =
      1 - expect (fun x => D (noiseOp ρ f x)) / Real.sqrt 2 := by
    have hfun : (fun x => phi (noiseOp ρ f x)) =
        fun x => 1 + (-(1 / Real.sqrt 2)) * D (noiseOp ρ f x) := by
      funext x; simp only [phi]; ring
    rw [hfun, expect_add, expect_const, expect_smul]
    ring
  have hs2 : 0 < Real.sqrt 2 := by positivity
  rw [hEphi, phi] at hphi_gap
  unfold deficit
  rw [abs_of_pos hρ0]
  have hdiv : D ρ / Real.sqrt 2 < expect (fun x => D (noiseOp ρ f x)) / Real.sqrt 2 := by linarith
  have hD : D ρ < expect (fun x => D (noiseOp ρ f x)) :=
    (div_lt_div_iff_of_pos_right hs2).mp hdiv
  linarith

private lemma piece3_main {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hbdd : IsBounded f) (hW_lo : 1 / 2 < W1 f) (hW_hi : W1 f ≤ 77 / 100)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) : 0 < deficit ρ f := by
  set W := W1 f
  rcases le_or_gt W (29/50) with hb0 | hb0
  · refine piece3_from_bounds (P2_ub := 37/10) (P3_ub := 304/5) hbal hbdd hρ0 hρ1 hb0 (by norm_num) ?_ ?_ (by norm_num)
    · have := Pk2_box_le (W_lo := 1/2) (W_hi := 29/50) (L2 := 1003/1000) (R2 := 531/1000) (S2 := 121/100)
        (by norm_num) hW_lo.le hb0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have := Pk3_box_le (W_lo := 1/2) (W_hi := 29/50) (L3 := 299/250) (R3 := 221/250) (S3 := 5569/1000)
        (by norm_num) hW_lo.le hb0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
  rcases le_or_gt W (16/25) with hb1 | hb1
  · refine piece3_from_bounds (P2_ub := 37/10) (P3_ub := 279/5) hbal hbdd hρ0 hρ1 hb1 (by norm_num) ?_ ?_ (by norm_num)
    · have := Pk2_box_le (W_lo := 29/50) (W_hi := 16/25) (L2 := 1053/1000) (R2 := 487/1000) (S2 := 643/500)
        (by norm_num) hb0.le hb1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have := Pk3_box_le (W_lo := 29/50) (W_hi := 16/25) (L3 := 1257/1000) (R3 := 811/1000) (S3 := 6529/1000)
        (by norm_num) hb0.le hb1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
  rcases le_or_gt W (137/200) with hb2 | hb2
  · refine piece3_from_bounds (P2_ub := 37/10) (P3_ub := 51) hbal hbdd hρ0 hρ1 hb2 (by norm_num) ?_ ?_ (by norm_num)
    · have := Pk2_box_le (W_lo := 16/25) (W_hi := 137/200) (L2 := 109/100) (R2 := 451/1000) (S2 := 659/500)
        (by norm_num) hb1.le hb2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have := Pk3_box_le (W_lo := 16/25) (W_hi := 137/200) (L3 := 13/10) (R3 := 751/1000) (S3 := 7163/1000)
        (by norm_num) hb1.le hb2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
  rcases le_or_gt W (143/200) with hb3 | hb3
  · refine piece3_from_bounds (P2_ub := 18/5) (P3_ub := 232/5) hbal hbdd hρ0 hρ1 hb3 (by norm_num) ?_ ?_ (by norm_num)
    · have := Pk2_box_le (W_lo := 137/200) (W_hi := 143/200) (L2 := 1113/1000) (R2 := 421/1000) (S2 := 263/200)
        (by norm_num) hb2.le hb3 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have := Pk3_box_le (W_lo := 137/200) (W_hi := 143/200) (L3 := 166/125) (R3 := 351/500) (S3 := 7459/1000)
        (by norm_num) hb2.le hb3 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
  rcases le_or_gt W (37/50) with hb4 | hb4
  · refine piece3_from_bounds (P2_ub := 18/5) (P3_ub := 439/10) hbal hbdd hρ0 hρ1 hb4 (by norm_num) ?_ ?_ (by norm_num)
    · have := Pk2_box_le (W_lo := 143/200) (W_hi := 37/50) (L2 := 1133/1000) (R2 := 401/1000) (S2 := 1317/1000)
        (by norm_num) hb3.le hb4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have := Pk3_box_le (W_lo := 143/200) (W_hi := 37/50) (L3 := 1351/1000) (R3 := 167/250) (S3 := 7731/1000)
        (by norm_num) hb3.le hb4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
  rcases le_or_gt W (151/200) with hb5 | hb5
  · refine piece3_from_bounds (P2_ub := 7/2) (P3_ub := 411/10) hbal hbdd hρ0 hρ1 hb5 (by norm_num) ?_ ?_ (by norm_num)
    · have := Pk2_box_le (W_lo := 37/50) (W_hi := 151/200) (L2 := 143/125) (R2 := 383/1000) (S2 := 162/125)
        (by norm_num) hb4.le hb5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have := Pk3_box_le (W_lo := 37/50) (W_hi := 151/200) (L3 := 273/200) (R3 := 319/500) (S3 := 1941/250)
        (by norm_num) hb4.le hb5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
  rcases le_or_gt W (153/200) with hb6 | hb6
  · refine piece3_from_bounds (P2_ub := 7/2) (P3_ub := 197/5) hbal hbdd hρ0 hρ1 hb6 (by norm_num) ?_ ?_ (by norm_num)
    · have := Pk2_box_le (W_lo := 151/200) (W_hi := 153/200) (L2 := 144/125) (R2 := 93/250) (S2 := 1283/1000)
        (by norm_num) hb5.le hb6 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have := Pk3_box_le (W_lo := 151/200) (W_hi := 153/200) (L3 := 687/500) (R3 := 619/1000) (S3 := 7789/1000)
        (by norm_num) hb5.le hb6 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
  · refine piece3_from_bounds (P2_ub := 17/5) (P3_ub := 191/5) hbal hbdd hρ0 hρ1 hW_hi (by norm_num) ?_ ?_ (by norm_num)
    · have := Pk2_box_le (W_lo := 153/200) (W_hi := 77/100) (L2 := 231/200) (R2 := 91/250) (S2 := 1269/1000)
        (by norm_num) hb6.le hW_hi (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have := Pk3_box_le (W_lo := 153/200) (W_hi := 77/100) (L3 := 1379/1000) (R3 := 303/500) (S3 := 3877/500)
        (by norm_num) hb6.le hW_hi (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith

/-! ## Piece 1 (`9/20 ≤ |fc f {i0}|`) -/

private lemma Pk2_le_seven_halves {W M0 : ℝ} (hW : 0 ≤ W) (hWM : W ≤ M0) :
    Pk2 W M0 (1 / 4) ≤ (7 / 2 : ℝ) * M0 ^ 2 := by
  rcases eq_or_lt_of_le (show 0 ≤ M0 by linarith) with hM0 | hM0
  · subst hM0
    have hW0 : W = 0 := by linarith
    subst hW0
    unfold Pk2
    simp
  · set θ := W / M0
    have hθ0 : 0 ≤ θ := div_nonneg hW hM0.le
    have hθ1 : θ ≤ 1 := (div_le_one hM0).mpr hWM
    have hW_eq : W = θ * M0 := by dsimp [θ]; field_simp [hM0.ne']
    have hMW_eq : M0 - W = (1 - θ) * M0 := by rw [hW_eq]; ring
    set x := Real.sqrt θ
    set y := Real.sqrt (1 - θ)
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hx2 : x ^ 2 = θ := Real.sq_sqrt hθ0
    have hy2 : y ^ 2 = 1 - θ := Real.sq_sqrt (by linarith)
    have hxy : x ^ 2 + y ^ 2 = 1 := by linarith
    have hℓ_eq : (3 * W ^ 2) ^ ((1 : ℝ) / 4) = (3 : ℝ) ^ ((1 : ℝ) / 4) * x * Real.sqrt M0 := by
      have hpos : 0 ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) * x * Real.sqrt M0 :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hx0) (Real.sqrt_nonneg _)
      have hL0 : 0 ≤ (3 * W ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
      refine (pow_le_pow_iff_left₀ hL0 hpos (by norm_num : 4 ≠ 0)).mp ?_ |>.antisymm
        ((pow_le_pow_iff_left₀ hpos hL0 (by norm_num : 4 ≠ 0)).mp ?_)
      · rw [show ((3 * W ^ 2) ^ ((1 : ℝ) / 4)) ^ 4 = 3 * W ^ 2 by
          rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]
        rw [mul_pow, mul_pow, show ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 3 by
          rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)]
        rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2,
          show Real.sqrt M0 ^ 4 = (Real.sqrt M0 ^ 2) ^ 2 by ring, Real.sq_sqrt hM0.le, hW_eq]
        ring_nf; exact le_rfl
      · rw [show ((3 * W ^ 2) ^ ((1 : ℝ) / 4)) ^ 4 = 3 * W ^ 2 by
          rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]
        rw [mul_pow, mul_pow, show ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 3 by
          rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)]
        rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2,
          show Real.sqrt M0 ^ 4 = (Real.sqrt M0 ^ 2) ^ 2 by ring, Real.sq_sqrt hM0.le, hW_eq]
        ring_nf; exact le_rfl
    have hℓ_ub : (3 : ℝ) ^ ((1 : ℝ) / 4) ≤ 132 / 100 := by
      have h0 : 0 ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
      refine (pow_le_pow_iff_left₀ h0 (by norm_num) (by norm_num : 4 ≠ 0)).mp ?_
      rw [show ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 3 by
        rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)]
      norm_num
    have h15_ub : Real.sqrt 15 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have ht1 : 3 * W ^ 2 = 3 * x ^ 4 * M0 ^ 2 := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2, hW_eq]; ring
    have ht2 : 4 * (1 / 4 : ℝ) ^ 2 * Real.sqrt (15 * W ^ 3 * (M0 - W)) ≤ x ^ 3 * y * M0 ^ 2 := by
      have hsq : Real.sqrt (15 * W ^ 3 * (M0 - W)) = Real.sqrt 15 * x ^ 3 * y * M0 ^ 2 := by
        have h1 : 15 * W ^ 3 * (M0 - W) = 15 * (x ^ 3 * y * M0 ^ 2) ^ 2 := by
          rw [mul_pow, mul_pow, show (x ^ 3) ^ 2 = (x ^ 2) ^ 3 by ring, hx2, hy2, hMW_eq, hW_eq]
          ring
        rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
        ring
      rw [hsq]
      have hnn : 0 ≤ x ^ 3 * y * M0 ^ 2 := by positivity
      calc 4 * (1 / 4 : ℝ) ^ 2 * (Real.sqrt 15 * x ^ 3 * y * M0 ^ 2)
          = (Real.sqrt 15 / 4) * (x ^ 3 * y * M0 ^ 2) := by ring
        _ ≤ 1 * (x ^ 3 * y * M0 ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hnn
        _ = x ^ 3 * y * M0 ^ 2 := one_mul _
    have ht3 : 6 * ((3 * W ^ 2) ^ ((1 : ℝ) / 4)) ^ 2 * (3 * (1 / 4 : ℝ) * Real.sqrt (M0 - W)) ^ 2 ≤
        6 * x ^ 2 * y ^ 2 * M0 ^ 2 := by
      rw [hℓ_eq]
      have hsM : Real.sqrt (M0 - W) ^ 2 = y ^ 2 * M0 := by
        rw [Real.sq_sqrt (by linarith), hy2, hMW_eq]
      have hc : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 ≤ 175 / 100 := by
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((1 : ℝ) / 4)]
      have heq : 6 * ((3 : ℝ) ^ ((1 : ℝ) / 4) * x * Real.sqrt M0) ^ 2 *
          (3 * (1 / 4 : ℝ) * Real.sqrt (M0 - W)) ^ 2 =
          (27 / 8 : ℝ) * (((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) * (x ^ 2 * y ^ 2 * M0 ^ 2) := by
        calc 6 * ((3 : ℝ) ^ ((1 : ℝ) / 4) * x * Real.sqrt M0) ^ 2 *
              (3 * (1 / 4 : ℝ) * Real.sqrt (M0 - W)) ^ 2
            = (27 / 8 : ℝ) * ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * x ^ 2 * Real.sqrt M0 ^ 2 *
                Real.sqrt (M0 - W) ^ 2 := by ring
          _ = (27 / 8 : ℝ) * ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * x ^ 2 * M0 * (y ^ 2 * M0) := by
                rw [Real.sq_sqrt hM0.le, hsM]
          _ = _ := by ring
      rw [heq]
      have hnn : 0 ≤ x ^ 2 * y ^ 2 * M0 ^ 2 := by positivity
      nlinarith
    have ht4 : 4 * (3 * W ^ 2) ^ ((1 : ℝ) / 4) * (3 * (1 / 4 : ℝ) * Real.sqrt (M0 - W)) ^ 3 ≤
        (9 / 4 : ℝ) * x * y ^ 3 * M0 ^ 2 := by
      rw [hℓ_eq]
      have hsM : Real.sqrt (M0 - W) = y * Real.sqrt M0 := by
        rw [hMW_eq, Real.sqrt_mul (by linarith)]
      have heq : 4 * ((3 : ℝ) ^ ((1 : ℝ) / 4) * x * Real.sqrt M0) *
          (3 * (1 / 4 : ℝ) * (y * Real.sqrt M0)) ^ 3 =
          (27 / 16 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 4) * (x * y ^ 3 * (Real.sqrt M0 ^ 2) ^ 2) := by
        ring
      rw [hsM, heq, Real.sq_sqrt hM0.le]
      have hnn : 0 ≤ x * y ^ 3 * M0 ^ 2 := by positivity
      calc (27 / 16 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 4) * (x * y ^ 3 * M0 ^ 2)
          ≤ (27 / 16 : ℝ) * (132 / 100 : ℝ) * (x * y ^ 3 * M0 ^ 2) := by gcongr
        _ ≤ (9 / 4 : ℝ) * (x * y ^ 3 * M0 ^ 2) := by nlinarith
        _ = (9 / 4 : ℝ) * x * y ^ 3 * M0 ^ 2 := by ring
    have ht5 : (3 * (1 / 4 : ℝ) * Real.sqrt (M0 - W)) ^ 4 ≤ (1 / 3 : ℝ) * y ^ 4 * M0 ^ 2 := by
      have hsM : Real.sqrt (M0 - W) ^ 4 = y ^ 4 * M0 ^ 2 := by
        have : Real.sqrt (M0 - W) ^ 2 = y ^ 2 * M0 := by rw [Real.sq_sqrt (by linarith), hy2, hMW_eq]
        calc Real.sqrt (M0 - W) ^ 4 = (Real.sqrt (M0 - W) ^ 2) ^ 2 := by ring
          _ = (y ^ 2 * M0) ^ 2 := by rw [this]
          _ = y ^ 4 * M0 ^ 2 := by ring
      calc (3 * (1 / 4 : ℝ) * Real.sqrt (M0 - W)) ^ 4 = (81 / 256 : ℝ) * Real.sqrt (M0 - W) ^ 4 := by ring
        _ = (81 / 256 : ℝ) * (y ^ 4 * M0 ^ 2) := by rw [hsM]
        _ ≤ (1 / 3 : ℝ) * (y ^ 4 * M0 ^ 2) := by nlinarith [show 0 ≤ y ^ 4 * M0 ^ 2 by positivity]
        _ = (1 / 3 : ℝ) * y ^ 4 * M0 ^ 2 := by ring
    have hpoly : 3 * x ^ 4 + x ^ 3 * y + 6 * x ^ 2 * y ^ 2 + (9 / 4 : ℝ) * x * y ^ 3 + (1 / 3 : ℝ) * y ^ 4 ≤
        (7 / 2 : ℝ) := by
      have hsq1 : (7 / 2 : ℝ) = (7 / 2 : ℝ) * (x ^ 2 + y ^ 2) ^ 2 := by rw [hxy]; ring
      rw [hsq1]
      have hdiff : (7 / 2 : ℝ) * (x ^ 2 + y ^ 2) ^ 2 -
          (3 * x ^ 4 + x ^ 3 * y + 6 * x ^ 2 * y ^ 2 + (9 / 4 : ℝ) * x * y ^ 3 + (1 / 3 : ℝ) * y ^ 4) =
          1 / 2 * x ^ 2 * (x - y) ^ 2 + 1 / 2 * y ^ 2 * (x - 9 / 4 * y) ^ 2 +
            (61 / 96 : ℝ) * y ^ 4 := by ring
      have hpos : 0 ≤ 1 / 2 * x ^ 2 * (x - y) ^ 2 + 1 / 2 * y ^ 2 * (x - 9 / 4 * y) ^ 2 +
          (61 / 96 : ℝ) * y ^ 4 := by positivity
      linarith
    unfold Pk2
    calc 3 * W ^ 2 + 4 * (1 / 4 : ℝ) ^ 2 * Real.sqrt (15 * W ^ 3 * (M0 - W)) +
          6 * ((3 * W ^ 2) ^ ((1 : ℝ) / 4)) ^ 2 * (3 * (1 / 4 : ℝ) * Real.sqrt (M0 - W)) ^ 2 +
          4 * (3 * W ^ 2) ^ ((1 : ℝ) / 4) * (3 * (1 / 4 : ℝ) * Real.sqrt (M0 - W)) ^ 3 +
          (3 * (1 / 4 : ℝ) * Real.sqrt (M0 - W)) ^ 4
        ≤ (3 * x ^ 4 + x ^ 3 * y + 6 * x ^ 2 * y ^ 2 + (9 / 4 : ℝ) * x * y ^ 3 +
            (1 / 3 : ℝ) * y ^ 4) * M0 ^ 2 := by linarith
      _ ≤ (7 / 2 : ℝ) * M0 ^ 2 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)

private lemma D_neg (t : ℝ) : D (-t) = D t := by
  unfold D; simp [neg_sq]

private lemma piece1_poly_gap {c0 M0 ρ : ℝ}
    (hc0 : 9 / 20 ≤ c0) (hc0_lt1 : c0 < 1) (hM0_nn : 0 ≤ M0) (hM0_le : M0 ≤ 1 - c0)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) :
    0 < (Real.sqrt 2 / 8 : ℝ) * (c0 * (1 - c0) * (1 - ρ ^ 2)) +
      (5 * Real.sqrt 2 / 128 : ℝ) * ((1 - c0 ^ 2) * (1 - ρ ^ 2)) * ρ ^ 2 -
      (38 / 100 : ℝ) * M0 * ρ ^ 2 - (7 / 5 : ℝ) * M0 ^ 2 * ρ ^ 2 := by
  have hc0_le1 : c0 ≤ 1 := hc0_lt1.le
  have hs2_ge : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hρ2_le : ρ ^ 2 ≤ 1 / 16 := by nlinarith
  have h1c0 : 0 ≤ 1 - c0 := by linarith
  have h1mρ : 15 / 16 ≤ 1 - ρ ^ 2 := by linarith
  have hM2 : M0 ^ 2 ≤ (1 - c0) ^ 2 := pow_le_pow_left₀ hM0_nn hM0_le 2
  have h1 : (38 / 100 : ℝ) * M0 * ρ ^ 2 ≤ (38 / 100 : ℝ) * (1 - c0) * ρ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM0_le (by norm_num)) (sq_nonneg ρ)
  have h2 : (7 / 5 : ℝ) * M0 ^ 2 * ρ ^ 2 ≤ (7 / 5 : ℝ) * (1 - c0) ^ 2 * ρ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 (by norm_num)) (sq_nonneg ρ)
  have h_t1 : (1 - c0) * (15 / 16 * (1414 / 1000 / 8 * c0)) ≤
      (Real.sqrt 2 / 8 : ℝ) * (c0 * (1 - c0) * (1 - ρ ^ 2)) := by
    have hcc : 0 ≤ c0 * (1 - c0) := mul_nonneg (by linarith) h1c0
    have h_a : (1414 / 1000 / 8 : ℝ) * (c0 * (1 - c0)) ≤ (Real.sqrt 2 / 8) * (c0 * (1 - c0)) :=
      mul_le_mul_of_nonneg_right (by linarith) hcc
    have h_b : (1414 / 1000 / 8 : ℝ) * (c0 * (1 - c0)) * (15 / 16) ≤
        (Real.sqrt 2 / 8) * (c0 * (1 - c0)) * (1 - ρ ^ 2) :=
      mul_le_mul h_a h1mρ (by norm_num) (mul_nonneg (by positivity) hcc)
    linarith
  have hneg : (5 * Real.sqrt 2 / 128 : ℝ) * (1 + c0) * (1 - ρ ^ 2) -
      (38 / 100 + 7 / 5 * (1 - c0)) ≤ 0 := by
    have h_s : (5 * Real.sqrt 2 / 128 : ℝ) * (1 + c0) ≤ (5 * (3 / 2) / 128 : ℝ) * 2 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have h_s2 : (5 * Real.sqrt 2 / 128 : ℝ) * (1 + c0) * (1 - ρ ^ 2) ≤
        (5 * (3 / 2) / 128 : ℝ) * 2 * 1 :=
      mul_le_mul h_s (by linarith [sq_nonneg ρ]) (by linarith) (by norm_num)
    linarith
  have h16 : (1 / 16 : ℝ) * ((5 * Real.sqrt 2 / 128 : ℝ) * (1 + c0) * (1 - ρ ^ 2) -
      (38 / 100 + 7 / 5 * (1 - c0))) ≤
      ρ ^ 2 * ((5 * Real.sqrt 2 / 128 : ℝ) * (1 + c0) * (1 - ρ ^ 2) -
      (38 / 100 + 7 / 5 * (1 - c0))) :=
    mul_le_mul_of_nonpos_right hρ2_le hneg
  have h_t2_factor : 15 / 16 * (5 * (1414 / 1000) / 128 * (1 + c0)) ≤
      (5 * Real.sqrt 2 / 128 : ℝ) * (1 + c0) * (1 - ρ ^ 2) := by
    have h1c : 0 ≤ 1 + c0 := by linarith
    have h_a : (5 * (1414 / 1000) / 128 : ℝ) * (1 + c0) ≤ (5 * Real.sqrt 2 / 128) * (1 + c0) :=
      mul_le_mul_of_nonneg_right (by linarith) h1c
    have h_b : (5 * (1414 / 1000) / 128 : ℝ) * (1 + c0) * (15 / 16) ≤
        (5 * Real.sqrt 2 / 128) * (1 + c0) * (1 - ρ ^ 2) :=
      mul_le_mul h_a h1mρ (by norm_num) (mul_nonneg (by positivity) h1c)
    linarith
  have h_t3 : (1 - c0) * (15 / 16 * (5 * (1414 / 1000) / 128 * (1 + c0) * (1 / 16)) -
      (38 / 100 + 7 / 5 * (1 - c0)) * (1 / 16)) ≤
      (5 * Real.sqrt 2 / 128 : ℝ) * ((1 - c0 ^ 2) * (1 - ρ ^ 2)) * ρ ^ 2 -
      (38 / 100 : ℝ) * M0 * ρ ^ 2 - (7 / 5 : ℝ) * M0 ^ 2 * ρ ^ 2 := by
    have ha : (1 - c0) * (15 / 16 * (5 * (1414 / 1000) / 128 * (1 + c0) * (1 / 16)) -
        (38 / 100 + 7 / 5 * (1 - c0)) * (1 / 16)) ≤
        (1 - c0) * ((1 / 16 : ℝ) * ((5 * Real.sqrt 2 / 128 : ℝ) * (1 + c0) * (1 - ρ ^ 2) -
          (38 / 100 + 7 / 5 * (1 - c0)))) := by
      refine mul_le_mul_of_nonneg_left ?_ h1c0
      linarith
    have hb : (1 - c0) * ((1 / 16 : ℝ) * ((5 * Real.sqrt 2 / 128 : ℝ) * (1 + c0) * (1 - ρ ^ 2) -
        (38 / 100 + 7 / 5 * (1 - c0)))) ≤
        (1 - c0) * (ρ ^ 2 * ((5 * Real.sqrt 2 / 128 : ℝ) * (1 + c0) * (1 - ρ ^ 2) -
        (38 / 100 + 7 / 5 * (1 - c0)))) :=
      mul_le_mul_of_nonneg_left h16 h1c0
    have hc : (1 - c0) * (ρ ^ 2 * ((5 * Real.sqrt 2 / 128 : ℝ) * (1 + c0) * (1 - ρ ^ 2) -
        (38 / 100 + 7 / 5 * (1 - c0)))) =
        (5 * Real.sqrt 2 / 128 : ℝ) * ((1 - c0 ^ 2) * (1 - ρ ^ 2)) * ρ ^ 2 -
        (38 / 100 : ℝ) * (1 - c0) * ρ ^ 2 - (7 / 5 : ℝ) * (1 - c0) ^ 2 * ρ ^ 2 := by ring
    linarith
  have hlin : 0 < 15 / 16 * (1414 / 1000 / 8 * c0 +
        5 * (1414 / 1000) / 128 * (1 + c0) * (1 / 16)) -
      (38 / 100 + 7 / 5 * (1 - c0)) * (1 / 16) := by linarith
  have h3 : (1 - c0) * (15 / 16 * (1414 / 1000 / 8 * c0 +
        5 * (1414 / 1000) / 128 * (1 + c0) * (1 / 16)) -
      (38 / 100 + 7 / 5 * (1 - c0)) * (1 / 16)) ≤
      (Real.sqrt 2 / 8 : ℝ) * (c0 * (1 - c0) * (1 - ρ ^ 2)) +
      (5 * Real.sqrt 2 / 128 : ℝ) * ((1 - c0 ^ 2) * (1 - ρ ^ 2)) * ρ ^ 2 -
      (38 / 100 : ℝ) * M0 * ρ ^ 2 - (7 / 5 : ℝ) * M0 ^ 2 * ρ ^ 2 := by
    calc (1 - c0) * (15 / 16 * (1414 / 1000 / 8 * c0 +
            5 * (1414 / 1000) / 128 * (1 + c0) * (1 / 16)) -
          (38 / 100 + 7 / 5 * (1 - c0)) * (1 / 16))
        = (1 - c0) * (15 / 16 * (1414 / 1000 / 8 * c0)) +
          (1 - c0) * (15 / 16 * (5 * (1414 / 1000) / 128 * (1 + c0) * (1 / 16)) -
            (38 / 100 + 7 / 5 * (1 - c0)) * (1 / 16)) := by ring
      _ ≤ (Real.sqrt 2 / 8 : ℝ) * (c0 * (1 - c0) * (1 - ρ ^ 2)) +
          ((5 * Real.sqrt 2 / 128 : ℝ) * ((1 - c0 ^ 2) * (1 - ρ ^ 2)) * ρ ^ 2 -
            (38 / 100 : ℝ) * M0 * ρ ^ 2 - (7 / 5 : ℝ) * M0 ^ 2 * ρ ^ 2) := add_le_add h_t1 h_t3
      _ = _ := by ring
  exact lt_of_lt_of_le (mul_pos (by linarith) hlin) h3

private lemma piece1_zero_coord {M : ℕ} {f : (Fin (M + 1) → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hbdd : IsBounded f) (hc0 : 9 / 20 ≤ fc f {0}) (hc0_lt1 : fc f {0} < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) : 0 < deficit ρ f := by
  let g0 : (Fin M → Bool) → ℝ := fun x' => (f (Fin.cons true x') + f (Fin.cons false x')) / 2
  let g1 : (Fin M → Bool) → ℝ := fun x' => (f (Fin.cons true x') - f (Fin.cons false x')) / 2
  let A : (Fin M → Bool) → ℝ := noiseOp ρ g0
  let B : (Fin M → Bool) → ℝ := noiseOp ρ g1
  have hbal0 : IsBalanced g0 := by
    unfold IsBalanced at hbal ⊢
    have hexp_f : expect f = 0 := by unfold expect; rw [hbal, zero_div]
    rw [expect_succ] at hexp_f
    have hg0_exp : expect g0 = ((expect fun x' => f (Fin.cons true x')) +
        expect fun x' => f (Fin.cons false x')) / 2 := by
      unfold expect
      rw [← add_div, ← Finset.sum_add_distrib]
      simp only [g0, Finset.sum_div]
      refine Finset.sum_congr rfl fun x' _ => by ring
    have hexp_g0 : expect g0 = 0 := by linarith
    unfold expect at hexp_g0
    have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
    exact (div_eq_zero_iff.mp hexp_g0).resolve_right h2M
  have hc0_eq : fc f {0} = expect g1 := by
    unfold fc
    rw [expect_succ]
    have h1 : ∀ x', f (Fin.cons true x') * chi {0} (Fin.cons true x') = f (Fin.cons true x') := by
      intro x'; unfold chi; simp
    have h2 : ∀ x', f (Fin.cons false x') * chi {0} (Fin.cons false x') = -f (Fin.cons false x') := by
      intro x'; unfold chi; simp
    simp_rw [h1, h2]
    unfold expect
    rw [← add_div, ← Finset.sum_add_distrib]
    simp only [g1, Finset.sum_div]
    refine Finset.sum_congr rfl fun x' _ => by ring
  set c0 := fc f {0}
  have hg_sum_bdd : ∀ x', |g0 x'| + |g1 x'| ≤ 1 := fun x' => by
    have ht := abs_le.mp (hbdd (Fin.cons true x'))
    have hf := abs_le.mp (hbdd (Fin.cons false x'))
    dsimp [g0, g1]
    cases le_or_gt 0 ((f (Fin.cons true x') + f (Fin.cons false x')) / 2) with
    | inl h =>
      rw [abs_of_nonneg h]
      cases le_or_gt 0 ((f (Fin.cons true x') - f (Fin.cons false x')) / 2) with
      | inl h' => rw [abs_of_nonneg h']; linarith
      | inr h' => rw [abs_of_neg h']; linarith
    | inr h =>
      rw [abs_of_neg h]
      cases le_or_gt 0 ((f (Fin.cons true x') - f (Fin.cons false x')) / 2) with
      | inl h' => rw [abs_of_nonneg h']; linarith
      | inr h' => rw [abs_of_neg h']; linarith
  have hc0_le1 : c0 ≤ 1 := by
    rw [hc0_eq]
    calc expect g1 ≤ expect (fun _ => (1 : ℝ)) :=
          expect_mono fun x' => by linarith [(abs_le.mp (show |g1 x'| ≤ 1 by linarith [abs_nonneg (g0 x'), hg_sum_bdd x'])).2]
      _ = 1 := expect_const 1
  have hg1_bdd : IsBounded g1 := fun x' => by linarith [abs_nonneg (g0 x'), hg_sum_bdd x']
  have hρabs : |ρ| ≤ 1 := by rw [abs_of_pos hρ0]; linarith
  have hB_bdd : ∀ x', |B x'| ≤ 1 := fun x' => abs_noiseOp_le_one hρabs hg1_bdd x'
  have hAB_bdd : ∀ x', |ρ * B x'| + |A x'| ≤ 1 := fun x' => by
    have h1 : |ρ * B x'| ≤ |B x'| := by
      rw [abs_mul, abs_of_pos hρ0]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have h2 : |B x'| + |A x'| ≤ 1 := by
      dsimp [A, B]
      unfold noiseOp
      calc |∑ y', noiseKernel ρ x' y' * g1 y'| + |∑ y', noiseKernel ρ x' y' * g0 y'|
          ≤ (∑ y', |noiseKernel ρ x' y' * g1 y'|) + (∑ y', |noiseKernel ρ x' y' * g0 y'|) :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ y', noiseKernel ρ x' y' * (|g0 y'| + |g1 y'|) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (noiseKernel_nonneg hρabs x' y')]; ring
        _ ≤ ∑ y', noiseKernel ρ x' y' * 1 :=
            Finset.sum_le_sum fun y' _ =>
              mul_le_mul_of_nonneg_left (hg_sum_bdd y') (noiseKernel_nonneg hρabs x' y')
        _ = 1 := by simp [sum_noiseKernel]
    linarith
  set v := expect (fun x' => g1 x' ^ 2)
  have hv_le1 : v ≤ 1 := expect_sq_le_one hg1_bdd
  have hc0_sq_le_v : c0 ^ 2 ≤ v := by
    rw [hc0_eq]
    have hnn : 0 ≤ expect (fun x' => (g1 x' - expect g1) ^ 2) := expect_nonneg fun _ => sq_nonneg _
    have hexp : expect (fun x' => (g1 x' - expect g1) ^ 2) = v - expect g1 ^ 2 := by
      have : (fun x' => (g1 x' - expect g1) ^ 2) =
          fun x' => g1 x' ^ 2 - 2 * expect g1 * g1 x' + expect g1 ^ 2 := funext fun _ => by ring
      rw [this, expect_add, expect_sub, expect_smul, expect_const]
      ring
    linarith
  set M0 := min (1 - v) (1 - 2 * c0 + v)
  have hg0_sq : expect (fun x' => g0 x' ^ 2) ≤ M0 := by
    have h1 : expect (fun x' => g0 x' ^ 2) + v ≤ 1 := by
      have hpt : ∀ x', g0 x' ^ 2 + g1 x' ^ 2 = (f (Fin.cons true x') ^ 2 + f (Fin.cons false x') ^ 2) / 2 :=
        fun x' => by dsimp [g0, g1]; ring
      have hdiv2 : (expect fun x' => (f (Fin.cons true x') ^ 2 + f (Fin.cons false x') ^ 2) / 2) =
          ((expect fun x' => f (Fin.cons true x') ^ 2) + expect fun x' => f (Fin.cons false x') ^ 2) / 2 := by
        unfold expect; rw [← add_div, ← Finset.sum_add_distrib]
        simp only [Finset.sum_div, div_right_comm]
      have heq : expect (fun x' => g0 x' ^ 2) + v = expect (fun x => f x ^ 2) := by
        rw [← expect_add, expect_congr hpt, hdiv2, ← expect_succ (fun x => f x ^ 2)]
      rw [heq]; exact expect_sq_le_one hbdd
    have h2 : expect (fun x' => g0 x' ^ 2) ≤ 1 - 2 * c0 + v := by
      have hpt : ∀ x', g0 x' ^ 2 ≤ 1 - 2 * g1 x' + g1 x' ^ 2 := fun x' => by
        have hsum := hg_sum_bdd x'
        have h1' : |g0 x'| ≤ 1 - |g1 x'| := by linarith
        have h2' : g0 x' ^ 2 ≤ (1 - |g1 x'|) ^ 2 := by
          rw [← sq_abs (g0 x')]
          exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
        have h3' : (1 - |g1 x'|) ^ 2 = 1 - 2 * |g1 x'| + g1 x' ^ 2 := by
          calc (1 - |g1 x'|) ^ 2 = 1 - 2 * |g1 x'| + |g1 x'| ^ 2 := by ring
            _ = 1 - 2 * |g1 x'| + g1 x' ^ 2 := by rw [sq_abs]
        linarith [le_abs_self (g1 x')]
      calc expect (fun x' => g0 x' ^ 2) ≤ expect (fun x' => 1 - 2 * g1 x' + g1 x' ^ 2) :=
            expect_mono hpt
        _ = 1 - 2 * expect g1 + v := by
            rw [expect_add, expect_sub, expect_const, expect_smul]
        _ = 1 - 2 * c0 + v := by rw [← hc0_eq]
    exact le_min (by linarith) h2
  have hM0_le : M0 ≤ 1 - c0 := by
    have h1 : M0 ≤ 1 - v := min_le_left _ _
    have h2 : M0 ≤ 1 - 2 * c0 + v := min_le_right _ _
    linarith
  have hM0_nn : 0 ≤ M0 := (expect_nonneg fun _ => sq_nonneg _).trans hg0_sq
  have hA2 : expect (fun x' => A x' ^ 2) ≤ ρ ^ 2 * M0 := by
    have h1 := expect_sq_noiseOp_le_deg hbal0 hg0_sq (r := ρ) (by nlinarith)
    have hW1_le : W1 g0 ≤ M0 := (W1_le_expect_sq hbal0).trans hg0_sq
    have hMW : 0 ≤ M0 - W1 g0 := by linarith
    have hρ2_1 : ρ ^ 2 ≤ 1 := by nlinarith
    have hρ42 : ρ ^ 4 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ρ]
    calc expect (fun x' => A x' ^ 2)
        ≤ ρ ^ 2 * W1 g0 + ρ ^ 4 * (M0 - W1 g0) := h1
      _ ≤ ρ ^ 2 * W1 g0 + ρ ^ 2 * (M0 - W1 g0) := by gcongr
      _ = ρ ^ 2 * M0 := by ring
  have hA4 : expect (fun x' => A x' ^ 4) ≤ (7 / 2 : ℝ) * ρ ^ 4 * M0 ^ 2 := by
    have h1 := moments_u_four_bounded hbal0 hg0_sq hρ0.le (by nlinarith)
    have hW0 : 0 ≤ W1 g0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hWM : W1 g0 ≤ M0 := (W1_le_expect_sq hbal0).trans hg0_sq
    have h2 := Pk2_mono_rho hW0 hWM hρ0.le hρ1
    have h3 := Pk2_le_seven_halves hW0 hWM
    calc expect (fun x' => A x' ^ 4) ≤ ρ ^ 4 * Pk2 (W1 g0) M0 ρ := h1
      _ ≤ ρ ^ 4 * ((7 / 2 : ℝ) * M0 ^ 2) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = (7 / 2 : ℝ) * ρ ^ 4 * M0 ^ 2 := by ring
  have hB2_le : expect (fun x' => B x' ^ 2) ≤ c0 ^ 2 + ρ ^ 2 * (v - c0 ^ 2) := by
    rw [expect_sq_noiseOp]
    have hfc0 : fc g1 ∅ = c0 := by unfold fc chi; simpa using hc0_eq.symm
    have hv_eq : v = ∑ S : Finset (Fin M), fc g1 S ^ 2 := by
      have := plancherel g1 g1; simp_rw [← sq] at this; exact this
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅), Finset.card_empty, mul_zero,
      pow_zero, one_mul, hfc0]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅), hfc0] at hv_eq
    have hrest : ∑ S ∈ Finset.univ.erase ∅, ρ ^ (2 * S.card) * fc g1 S ^ 2 ≤
        ρ ^ 2 * ∑ S ∈ Finset.univ.erase ∅, fc g1 S ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      have hcard : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hpow : ρ ^ (2 * S.card) ≤ ρ ^ 2 := by
        have hsq : (ρ ^ 2) ^ S.card ≤ (ρ ^ 2) ^ 1 := pow_le_pow_of_le_one (sq_nonneg ρ) (by nlinarith) hcard
        simpa [pow_mul] using hsq
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    have hv_sub : ∑ S ∈ Finset.univ.erase ∅, fc g1 S ^ 2 = v - c0 ^ 2 := by linarith [hv_eq]
    rw [hv_sub] at hrest
    linarith
  have h1B2_ge : (1 - c0 ^ 2) * (1 - ρ ^ 2) ≤ 1 - expect (fun x' => B x' ^ 2) := by
    have : ρ ^ 2 * (v - c0 ^ 2) ≤ ρ ^ 2 * (1 - c0 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ρ)
    linarith [show (1 - c0 ^ 2) * (1 - ρ ^ 2) = 1 - (c0 ^ 2 + ρ ^ 2 * (1 - c0 ^ 2)) by ring]
  have h1B2_M0 : c0 * (1 - c0) * (1 - ρ ^ 2) ≤ 1 - expect (fun x' => B x' ^ 2) - M0 := by
    rcases le_or_gt v c0 with hvc | hvc
    · have hM : M0 ≤ 1 - 2 * c0 + v := min_le_right _ _
      have h1 : v - c0 ^ 2 ≤ c0 - c0 ^ 2 := by linarith
      have h2 : ρ ^ 2 * (v - c0 ^ 2) ≤ ρ ^ 2 * (c0 - c0 ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)
      nlinarith
    · have hM : M0 ≤ 1 - v := min_le_left _ _
      have h1 : (1 - ρ ^ 2) * (c0 - c0 ^ 2) ≤ (1 - ρ ^ 2) * (v - c0 ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
      nlinarith
  have hD_split : expect (fun x => D (noiseOp ρ f x)) =
      expect (fun x' => (D (ρ * B x' + A x') + D (ρ * B x' - A x')) / 2) := by
    rw [expect_succ, ← expect_add]
    have hdiv : ∀ (F : (Fin M → Bool) → ℝ), expect F / 2 = expect (fun x' => F x' / 2) := fun F => by
      rw [show (fun x' => F x' / 2) = fun x' => (1 / 2 : ℝ) * F x' from funext fun _ => by ring,
        expect_smul]; ring
    rw [hdiv]
    refine expect_congr fun x' => ?_
    have ht := noiseOp_cons ρ f true x'
    have hf := noiseOp_cons ρ f false x'
    dsimp [g0, g1, A, B] at ht hf ⊢
    try simp only [if_true, Bool.false_eq_true, if_false] at ht hf
    rw [ht, hf]
    have e1 : A x' + ρ * B x' = ρ * B x' + A x' := by ring
    have e2 : A x' + -ρ * B x' = -(ρ * B x' - A x') := by ring
    rw [e1, e2, D_neg]
  have hpt_low : ∀ x', ((Real.sqrt 2 / 8 : ℝ) * ρ ^ 2 + (5 * Real.sqrt 2 / 128 : ℝ) * ρ ^ 4) *
      (1 - B x' ^ 2) - ((Real.sqrt 2 / 8 + 38 / 100 * ρ ^ 2) * A x' ^ 2 + 2 / 5 * A x' ^ 4) ≤
      (D (ρ * B x' + A x') + D (ρ * B x' - A x')) / 2 - D |ρ| := by
    intro x'
    have hlow := D_sub_rho_lower_of_sq_le (hB := hB_bdd x') (hρ := hρabs)
    have hup := D_sub_half_add_sub_le (u := ρ * B x') (a := A x')
      (by rw [abs_mul, abs_of_pos hρ0]; exact mul_le_of_le_one_right (by linarith) (hB_bdd x') |>.trans hρ1)
      (hAB_bdd x')
    have hB2 : (ρ * B x') ^ 2 ≤ ρ ^ 2 := by
      have : B x' ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hB_bdd x')]
      nlinarith [sq_nonneg ρ]
    have hA2_nn : 0 ≤ A x' ^ 2 := sq_nonneg _
    have hquad : (Real.sqrt 2 / 8 + 38 / 100 * (ρ * B x') ^ 2) * A x' ^ 2 ≤
        (Real.sqrt 2 / 8 + 38 / 100 * ρ ^ 2) * A x' ^ 2 := by gcongr
    linarith
  have hE_low := expect_mono hpt_low
  rw [expect_sub, expect_sub, expect_smul, expect_add, expect_smul, expect_smul, expect_const,
    ← hD_split] at hE_low
  have hE_const : expect (fun x' => 1 - B x' ^ 2) = 1 - expect (fun x' => B x' ^ 2) := by
    rw [expect_sub, expect_const]
  rw [hE_const] at hE_low
  have h_gap : 0 < ((Real.sqrt 2 / 8 : ℝ) * ρ ^ 2 + (5 * Real.sqrt 2 / 128 : ℝ) * ρ ^ 4) *
      (1 - expect (fun x' => B x' ^ 2)) -
      ((Real.sqrt 2 / 8 + 38 / 100 * ρ ^ 2) * expect (fun x' => A x' ^ 2) +
        2 / 5 * expect (fun x' => A x' ^ 4)) := by
    have hA2_c : (Real.sqrt 2 / 8 + 38 / 100 * ρ ^ 2) * expect (fun x' => A x' ^ 2) ≤
        (Real.sqrt 2 / 8 + 38 / 100 * ρ ^ 2) * (ρ ^ 2 * M0) :=
      mul_le_mul_of_nonneg_left hA2 (by positivity [Real.sqrt_nonneg 2])
    have hA4_c : (2 / 5 : ℝ) * expect (fun x' => A x' ^ 4) ≤ (7 / 5 : ℝ) * ρ ^ 4 * M0 ^ 2 := by
      linarith
    have hpoly := piece1_poly_gap hc0 hc0_lt1 hM0_nn hM0_le hρ0 hρ1
    have hmul : 0 < ρ ^ 2 * ((Real.sqrt 2 / 8 : ℝ) * (c0 * (1 - c0) * (1 - ρ ^ 2)) +
        (5 * Real.sqrt 2 / 128 : ℝ) * ((1 - c0 ^ 2) * (1 - ρ ^ 2)) * ρ ^ 2 -
        (38 / 100 : ℝ) * M0 * ρ ^ 2 - (7 / 5 : ℝ) * M0 ^ 2 * ρ ^ 2) :=
      mul_pos (sq_pos_of_pos hρ0) hpoly
    have hB1 : (Real.sqrt 2 / 8 : ℝ) * ρ ^ 2 * (1 - expect (fun x' => B x' ^ 2) - M0) ≥
        (Real.sqrt 2 / 8 : ℝ) * ρ ^ 2 * (c0 * (1 - c0) * (1 - ρ ^ 2)) :=
      mul_le_mul_of_nonneg_left h1B2_M0 (by positivity)
    have hB2 : (5 * Real.sqrt 2 / 128 : ℝ) * ρ ^ 4 * (1 - expect (fun x' => B x' ^ 2)) ≥
        (5 * Real.sqrt 2 / 128 : ℝ) * ρ ^ 4 * ((1 - c0 ^ 2) * (1 - ρ ^ 2)) :=
      mul_le_mul_of_nonneg_left h1B2_ge (by positivity)
    linarith
  unfold deficit
  linarith

private lemma piece1_main {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hbdd : IsBounded f) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (i0 : Fin N) (hc0 : 9 / 20 ≤ |fc f {i0}|) (hc0_lt1 : |fc f {i0}| < 1) : 0 < deficit ρ f := by
  have hN : 0 < N := Fin.pos i0
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let σ : Fin (M + 1) ≃ Fin (M + 1) := Equiv.swap 0 i0
  let f1 : (Fin (M + 1) → Bool) → ℝ := fun x => f (x ∘ σ)
  have hbal1 : IsBalanced f1 := by
    unfold IsBalanced at hbal ⊢
    let e : (Fin (M + 1) → Bool) ≃ (Fin (M + 1) → Bool) := Equiv.piCongrLeft' (fun _ => Bool) σ
    have hsum : ∑ x : Fin (M + 1) → Bool, f (x ∘ σ) = ∑ y : Fin (M + 1) → Bool, f y := by
      let e' : (Fin (M + 1) → Bool) ≃ (Fin (M + 1) → Bool) :=
        { toFun := fun x => x ∘ σ
          invFun := fun y => y ∘ σ.symm
          left_inv := fun x => funext fun i => by simp
          right_inv := fun y => funext fun i => by simp }
      exact Equiv.sum_comp e' f
    rw [show (∑ x, f1 x) = ∑ y, f y from hsum]
    exact hbal
  have hbdd1 : IsBounded f1 := fun x => hbdd (x ∘ σ)
  have hfc1 : fc f1 {0} = fc f {i0} := by
    unfold fc expect
    congr 1
    let e' : (Fin (M + 1) → Bool) ≃ (Fin (M + 1) → Bool) :=
      { toFun := fun x => x ∘ σ
        invFun := fun y => y ∘ σ.symm
        left_inv := fun x => funext fun i => by simp
        right_inv := fun y => funext fun i => by simp }
    have hterm : ∀ x : Fin (M + 1) → Bool, f1 x * chi {0} x = f (e' x) * chi {i0} (e' x) := by
      intro x
      have hσi : σ i0 = 0 := Equiv.swap_apply_right 0 i0
      dsimp [f1, e']
      unfold chi
      simp [hσi]
    simp_rw [hterm]
    exact Equiv.sum_comp e' (fun y => f y * chi {i0} y)
  have hdef1 : deficit ρ f1 = deficit ρ f := by
    unfold deficit
    congr 1
    let e' : (Fin (M + 1) → Bool) ≃ (Fin (M + 1) → Bool) :=
      { toFun := fun x => x ∘ σ
        invFun := fun y => y ∘ σ.symm
        left_inv := fun x => funext fun i => by simp
        right_inv := fun y => funext fun i => by simp }
    have hnoise : ∀ x : Fin (M + 1) → Bool, noiseOp ρ f1 x = noiseOp ρ f (e' x) := by
      intro x
      unfold noiseOp
      have hker : ∀ y : Fin (M + 1) → Bool, noiseKernel ρ x y = noiseKernel ρ (e' x) (e' y) := by
        intro y
        unfold noiseKernel
        exact (Equiv.prod_comp σ (fun i => if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2)).symm
      simp_rw [hker]
      exact Equiv.sum_comp e' (fun y' => noiseKernel ρ (e' x) y' * f y')
    unfold expect
    simp_rw [hnoise]
    rw [Equiv.sum_comp e' (fun y => D (noiseOp ρ f y))]
  rw [← hdef1]
  rcases le_or_gt 0 (fc f1 {0}) with hpos | hneg
  · refine piece1_zero_coord hbal1 hbdd1 ?_ ?_ hρ0 hρ1
    · rwa [← abs_of_nonneg hpos, hfc1]
    · rwa [← abs_of_nonneg hpos, hfc1]
  · let f2 : (Fin (M + 1) → Bool) → ℝ := fun x => -f1 x
    have hbal2 : IsBalanced f2 := by
      unfold IsBalanced at hbal1 ⊢
      simp_rw [f2, Finset.sum_neg_distrib]
      linarith
    have hbdd2 : IsBounded f2 := fun x => by dsimp [f2]; rw [abs_neg]; exact hbdd1 x
    have hfc2 : 9 / 20 ≤ fc f2 {0} := by
      have heq : fc f2 {0} = -fc f1 {0} := by
        unfold fc expect
        have h : (∑ x, f2 x * chi {0} x) = -∑ x, f1 x * chi {0} x := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => by dsimp [f2]; ring
        rw [h, neg_div]
      rw [heq, ← abs_of_neg hneg, hfc1]
      exact hc0
    have hdef2 : deficit ρ f2 = deficit ρ f1 := by
      unfold deficit
      congr 1
      refine expect_congr fun x => ?_
      have hn : noiseOp ρ f2 x = -noiseOp ρ f1 x := by
        unfold noiseOp
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => by dsimp [f2]; ring
      rw [hn, D_neg]
    rw [← hdef2]
    have hfc2_lt1 : fc f2 {0} < 1 := by
      have heq : fc f2 {0} = -fc f1 {0} := by
        unfold fc expect
        have h : (∑ x, f2 x * chi {0} x) = -∑ x, f1 x * chi {0} x := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => by dsimp [f2]; ring
        rw [h, neg_div]
      rw [heq, ← abs_of_neg hneg, hfc1]
      exact hc0_lt1
    exact piece1_zero_coord hbal2 hbdd2 hfc2 hfc2_lt1 hρ0 hρ1

/-! ## Main theorem -/

private lemma noiseOp_zero_rho {N : ℕ} {f : (Fin N → Bool) → ℝ} (hbal : IsBalanced f)
    (x : Fin N → Bool) : noiseOp 0 f x = 0 := by
  rw [noiseOp_walsh]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : S = ∅
  · subst hS
    have hfc0 : fc f ∅ = 0 := by unfold fc expect chi IsBalanced at *; simp [hbal]
    simp [hfc0]
  · have hne : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    simp [hne]

private lemma D_lower_bound {t : ℝ} (ht : |t| ≤ 1) :
    Real.sqrt 2 - Real.sqrt 2 / 8 * t ^ 2 - 1 / 4 * t ^ 4 ≤ D t := by
  unfold D
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  let s := Real.sqrt (1 - t ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg t]
  have ht2_eq : t ^ 2 = 1 - s ^ 2 := by linarith
  have hsqrt2_ge : (7 : ℝ) / 5 ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcross_nonneg : 0 ≤ (1 - t ^ 2 / 8) * t ^ 4 := by
    have : 0 ≤ 1 - t ^ 2 / 8 := by linarith
    positivity
  have hsq_le : (Real.sqrt 2 - Real.sqrt 2 / 8 * t ^ 2 - 1 / 4 * t ^ 4) ^ 2 ≤ 1 + s := by
    have h1 : (Real.sqrt 2 - Real.sqrt 2 / 8 * t ^ 2 - 1 / 4 * t ^ 4) ^ 2 =
        Real.sqrt 2 ^ 2 * (1 - t ^ 2 / 8) ^ 2 -
          Real.sqrt 2 / 2 * ((1 - t ^ 2 / 8) * t ^ 4) + t ^ 8 / 16 := by ring
    have h2 : (7 : ℝ) / 5 / 2 * ((1 - t ^ 2 / 8) * t ^ 4) ≤
        Real.sqrt 2 / 2 * ((1 - t ^ 2 / 8) * t ^ 4) :=
      mul_le_mul_of_nonneg_right (by linarith) hcross_nonneg
    have hpoly : 2 * (1 - t ^ 2 / 8) ^ 2 - 7 / 10 * ((1 - t ^ 2 / 8) * t ^ 4) + t ^ 8 / 16 ≤ 1 + s := by
      have ht4_eq : t ^ 4 = (1 - s ^ 2) ^ 2 := by rw [← ht2_eq]; ring
      have ht8_eq : t ^ 8 = (1 - s ^ 2) ^ 4 := by rw [← ht2_eq]; ring
      rw [ht2_eq, ht4_eq, ht8_eq]
      have hfactor : 1 + s - (2 * (1 - (1 - s ^ 2) / 8) ^ 2 -
          7 / 10 * ((1 - (1 - s ^ 2) / 8) * (1 - s ^ 2) ^ 2) + (1 - s ^ 2) ^ 4 / 16) =
          (s - 1) ^ 2 * (3 + 166 * s + 117 * s ^ 2 + 24 * s ^ 4 +
            s ^ 3 * (68 - 20 * s ^ 2 - 10 * s ^ 3)) / 160 := by ring
      have h68 : 0 ≤ 68 - 20 * s ^ 2 - 10 * s ^ 3 := by
        have : s ^ 2 ≤ 1 := by nlinarith
        have : s ^ 3 ≤ 1 := by nlinarith
        linarith
      have hnum : 0 ≤ (s - 1) ^ 2 * (3 + 166 * s + 117 * s ^ 2 + 24 * s ^ 4 +
          s ^ 3 * (68 - 20 * s ^ 2 - 10 * s ^ 3)) / 160 := by positivity
      linarith
    rw [h1, hsqrt2_sq]
    linarith
  exact Real.le_sqrt_of_sq_le hsq_le

private lemma D_upper_bound {t : ℝ} (ht : |t| ≤ 1) :
    D t ≤ Real.sqrt 2 - Real.sqrt 2 / 8 * t ^ 2 := by
  unfold D
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  have hsqrt1 : Real.sqrt (1 - t ^ 2) ≤ 1 - t ^ 2 / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith [sq_nonneg (t ^ 2)]⟩
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrhs_nonneg : 0 ≤ Real.sqrt 2 - Real.sqrt 2 / 8 * t ^ 2 := by
    have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nonneg, ?_⟩
  have hsq : (Real.sqrt 2 - Real.sqrt 2 / 8 * t ^ 2) ^ 2 =
      Real.sqrt 2 ^ 2 * (1 - t ^ 2 / 4 + t ^ 4 / 64) := by ring
  rw [hsq, hsqrt2_sq]
  nlinarith [sq_nonneg (t ^ 2)]


private lemma smallW1_strict {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hbdd : IsBounded f) (hW1 : W1 f ≤ 1 / 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) : 0 < deficit ρ f := by
  unfold deficit
  have hρ_abs : |ρ| ≤ 1 := by rw [abs_of_pos hρ0]; linarith
  have hρ2_le1 : ρ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hρ_abs]
  have hρ2_le : ρ ^ 2 ≤ 1 / 16 := by nlinarith
  have hf2 : expect (fun x => f x ^ 2) ≤ 1 := expect_sq_le_one hbdd
  have hE2 : expect (fun x => (noiseOp ρ f x) ^ 2) ≤ ρ ^ 2 * (1 + ρ ^ 2) / 2 := by
    have h := expect_sq_noiseOp_le_deg hbal hf2 hρ2_le1 (r := ρ)
    have hdiff : ρ ^ 2 * W1 f + ρ ^ 4 * (1 - W1 f) ≤ ρ ^ 2 * (1 / 2) + ρ ^ 4 * (1 - 1 / 2) := by
      have : ρ ^ 4 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ρ]
      nlinarith
    linarith
  let r₁ : ℝ := 1 / Real.sqrt 3
  let r₂ : ℝ := Real.sqrt 3 * ρ
  have hr1_sq : r₁ ^ 2 = 1 / 3 := by
    dsimp [r₁]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hr2_sq : r₂ ^ 2 = 3 * ρ ^ 2 := by
    dsimp [r₂]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hr2_sq_le1 : r₂ ^ 2 ≤ 1 := by
    rw [hr2_sq]; linarith
  have hcomp : ∀ x, noiseOp ρ f x = noiseOp r₁ (noiseOp r₂ f) x := by
    intro x
    rw [noiseOp_comp]
    have hr12 : r₁ * r₂ = ρ := by
      dsimp [r₁, r₂]
      have hsq : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    rw [hr12]
  have hE4_bonami : expect (fun x => (noiseOp ρ f x) ^ 4) ≤
      (expect (fun x => (noiseOp r₂ f x) ^ 2)) ^ 2 := by
    simp_rw [hcomp]
    exact bonami_two_four N r₁ hr1_sq.le (noiseOp r₂ f)
  have hE2_r2 : expect (fun x => (noiseOp r₂ f x) ^ 2) ≤
      3 * ρ ^ 2 * (1 + 3 * ρ ^ 2) / 2 := by
    have h := expect_sq_noiseOp_le_deg hbal hf2 hr2_sq_le1 (r := r₂)
    rw [hr2_sq] at h
    have hr2_pow4 : r₂ ^ 4 = (3 * ρ ^ 2) ^ 2 := by
      calc r₂ ^ 4 = (r₂ ^ 2) ^ 2 := by ring
        _ = (3 * ρ ^ 2) ^ 2 := by rw [hr2_sq]
    rw [hr2_pow4] at h
    have hdiff : 3 * ρ ^ 2 * W1 f + (3 * ρ ^ 2) ^ 2 * (1 - W1 f) ≤
        3 * ρ ^ 2 * (1 / 2) + (3 * ρ ^ 2) ^ 2 * (1 - 1 / 2) := by
      have : (3 * ρ ^ 2) ^ 2 ≤ 3 * ρ ^ 2 := by nlinarith [sq_nonneg ρ]
      nlinarith
    linarith
  have hE2_r2_nonneg : 0 ≤ expect (fun x => (noiseOp r₂ f x) ^ 2) := by
    unfold expect
    exact div_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) (by positivity)
  have hE4 : expect (fun x => (noiseOp ρ f x) ^ 4) ≤ (3 * ρ ^ 2 * (1 + 3 * ρ ^ 2) / 2) ^ 2 :=
    hE4_bonami.trans (pow_le_pow_left₀ hE2_r2_nonneg hE2_r2 2)
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hED : Real.sqrt 2 - Real.sqrt 2 / 8 * expect (fun x => (noiseOp ρ f x) ^ 2) -
      1 / 4 * expect (fun x => (noiseOp ρ f x) ^ 4) ≤ expect (fun x => D (noiseOp ρ f x)) := by
    unfold expect
    have hsum : ∑ x : Fin N → Bool, (Real.sqrt 2 - Real.sqrt 2 / 8 * (noiseOp ρ f x) ^ 2 -
        1 / 4 * (noiseOp ρ f x) ^ 4) ≤ ∑ x : Fin N → Bool, D (noiseOp ρ f x) :=
      Finset.sum_le_sum fun x _ => D_lower_bound (abs_noiseOp_le_one hρ_abs hbdd x)
    have hL : (∑ x : Fin N → Bool, (Real.sqrt 2 - Real.sqrt 2 / 8 * (noiseOp ρ f x) ^ 2 -
        1 / 4 * (noiseOp ρ f x) ^ 4)) / (2 : ℝ) ^ N =
        Real.sqrt 2 - Real.sqrt 2 / 8 * ((∑ x, (noiseOp ρ f x) ^ 2) / (2 : ℝ) ^ N) -
          1 / 4 * ((∑ x, (noiseOp ρ f x) ^ 4) / (2 : ℝ) ^ N) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum]
      push_cast
      rw [sub_div, sub_div, mul_div_cancel_left₀ _ h2N.ne', mul_div_assoc', mul_div_assoc']
    rw [← hL]
    exact div_le_div_of_nonneg_right hsum h2N.le
  have hD_rho : D |ρ| ≤ Real.sqrt 2 - Real.sqrt 2 / 8 * ρ ^ 2 := by
    have h := D_upper_bound (t := |ρ|) (by simpa using hρ_abs)
    simpa [sq_abs] using h
  have hsqrt2_ge : (7 : ℝ) / 5 ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hineq : 1 / 4 * (3 * ρ ^ 2 * (1 + 3 * ρ ^ 2) / 2) ^ 2 <
      Real.sqrt 2 / 8 * (ρ ^ 2 - ρ ^ 2 * (1 + ρ ^ 2) / 2) := by
    have hfactor1 : 1 / 4 * (3 * ρ ^ 2 * (1 + 3 * ρ ^ 2) / 2) ^ 2 =
        ρ ^ 2 * (9 * ρ ^ 2 * (1 + 3 * ρ ^ 2) ^ 2 / 16) := by ring
    have hfactor2 : Real.sqrt 2 / 8 * (ρ ^ 2 - ρ ^ 2 * (1 + ρ ^ 2) / 2) =
        ρ ^ 2 * (Real.sqrt 2 * (1 - ρ ^ 2) / 16) := by ring
    rw [hfactor1, hfactor2]
    refine mul_lt_mul_of_pos_left ?_ (sq_pos_of_pos hρ0)
    have hL : 9 * ρ ^ 2 * (1 + 3 * ρ ^ 2) ^ 2 ≤ 9 * (1 / 16) * (1 + 3 * (1 / 16)) ^ 2 := by
      have h1 : 0 ≤ 9 * ρ ^ 2 := by positivity
      have h2 : 0 ≤ 1 + 3 * ρ ^ 2 := by positivity
      nlinarith
    have hR : 7 / 5 * (1 - 1 / 16) ≤ Real.sqrt 2 * (1 - ρ ^ 2) := by
      have : 0 ≤ 1 - ρ ^ 2 := by linarith
      nlinarith
    linarith
  have hE2_coeff : Real.sqrt 2 / 8 * expect (fun x => (noiseOp ρ f x) ^ 2) ≤
      Real.sqrt 2 / 8 * (ρ ^ 2 * (1 + ρ ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left hE2 (by positivity)
  have hE4_coeff : 1 / 4 * expect (fun x => (noiseOp ρ f x) ^ 4) ≤
      1 / 4 * (3 * ρ ^ 2 * (1 + 3 * ρ ^ 2) / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hE4 (by positivity)
  linarith

private lemma dictator_of_abs_fc_eq_one {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hbdd : IsBounded f) {i0 : Fin N} (h1 : |fc f {i0}| = 1) : IsDictator f := by
  set c := fc f {i0}
  have hc2 : c ^ 2 = 1 := by rw [← sq_abs c, h1, one_pow]
  have hf2 : expect (fun x => f x ^ 2) ≤ 1 := expect_sq_le_one hbdd
  have hchi2 : expect (fun x => chi {i0} x ^ 2) = 1 := by
    have := expect_chi_mul (N := N) {i0} {i0}
    simpa [← sq] using this
  have hexp_diff : expect (fun x => (f x - c * chi {i0} x) ^ 2) =
      expect (fun x => f x ^ 2) - 2 * c * fc f {i0} + c ^ 2 * expect (fun x => chi {i0} x ^ 2) := by
    have hfun : (fun x => (f x - c * chi {i0} x) ^ 2) =
        fun x => f x ^ 2 + (-2 * c) * (f x * chi {i0} x) + c ^ 2 * chi {i0} x ^ 2 := by
      funext x; ring
    rw [hfun, expect_add, expect_add, expect_smul, expect_smul]
    unfold fc; ring
  have hle0 : expect (fun x => (f x - c * chi {i0} x) ^ 2) ≤ 0 := by
    rw [hexp_diff, hchi2]
    change expect (fun x => f x ^ 2) - 2 * c * c + c ^ 2 * 1 ≤ 0
    linarith [hc2]
  have hzero : ∀ x, f x = c * chi {i0} x := by
    intro x
    have hpt := eq_zero_of_expect_le_zero (fun y => sq_nonneg (f y - c * chi {i0} y)) hle0 x
    have hsq : f x - c * chi {i0} x = 0 := sq_eq_zero_iff.mp hpt
    linarith
  rcases sq_eq_one_iff.mp hc2 with hc_pos | hc_neg
  · refine ⟨i0, Or.inl fun x => ?_⟩
    rw [hzero x, hc_pos, one_mul]
    unfold chi; cases hx : x i0 <;> simp [hx]
  · refine ⟨i0, Or.inr fun x => ?_⟩
    rw [hzero x, hc_neg]
    unfold chi; cases hx : x i0 <;> simp [hx]

private lemma deficit_eq_zero_of_isDictator {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hdict : IsDictator f) : deficit ρ f = 0 := by
  have hD_abs : D |ρ| = D ρ := by
    rcases le_total 0 ρ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, D_neg]
  obtain ⟨i, hi | hi⟩ := hdict
  · have hf_eq : f = chi {i} := funext fun x => by
      rw [hi]; unfold chi; cases hx : x i <;> simp [hx]
    have hnoise : ∀ x, noiseOp ρ f x = ρ * chi {i} x := by
      intro x; rw [hf_eq, noiseOp_chi]; simp
    unfold deficit
    have hD : expect (fun x => D (noiseOp ρ f x)) = D |ρ| := by
      have hpt : (fun x => D (noiseOp ρ f x)) = fun _ => D |ρ| := by
        funext x
        rw [hnoise x, hD_abs]
        unfold chi
        cases hx : x i <;> simp [hx, D_neg]
      rw [hpt, expect_const]
    linarith
  · have hf_eq : f = fun x => -chi {i} x := funext fun x => by
      rw [hi]; unfold chi; cases hx : x i <;> simp [hx]
    have hnoise : ∀ x, noiseOp ρ f x = -ρ * chi {i} x := by
      intro x
      have : noiseOp ρ (fun y => -chi {i} y) x = -noiseOp ρ (chi {i}) x := by
        unfold noiseOp; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hf_eq, this, noiseOp_chi]
      simp
    unfold deficit
    have hD : expect (fun x => D (noiseOp ρ f x)) = D |ρ| := by
      have hpt : (fun x => D (noiseOp ρ f x)) = fun _ => D |ρ| := by
        funext x
        rw [hnoise x, hD_abs]
        unfold chi
        cases hx : x i <;> simp [hx, D_neg]
      rw [hpt, expect_const]
    linarith

private lemma deficit_pos_of_pos_rho {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hbdd : IsBounded f) (hndict : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) : 0 < deficit ρ f := by
  by_cases hW_lo : W1 f ≤ 1 / 2
  · exact smallW1_strict hbal hbdd hW_lo hρ0 hρ1
  · push_neg at hW_lo
    by_cases hc0 : ∃ i0 : Fin N, 9 / 20 ≤ |fc f {i0}|
    · obtain ⟨i0, hi0⟩ := hc0
      have hle1 : |fc f {i0}| ≤ 1 := by
        have hfc2 : fc f {i0} ^ 2 ≤ W1 f := by
          unfold W1
          exact Finset.single_le_sum (fun j _ => sq_nonneg (fc f {j})) (Finset.mem_univ i0)
        have hW1 : W1 f ≤ 1 := (W1_le_expect_sq hbal).trans (expect_sq_le_one hbdd)
        have hsq : |fc f {i0}| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
        exact le_of_sq_le_sq hsq (by norm_num)
      have hlt1 : |fc f {i0}| < 1 := by
        rcases eq_or_lt_of_le hle1 with h1 | hlt
        · exact False.elim (hndict (dictator_of_abs_fc_eq_one hbdd h1))
        · exact hlt
      exact piece1_main hbal hbdd hρ0 hρ1 i0 hi0 hlt1
    · push_neg at hc0
      by_cases hW : 77 / 100 < W1 f
      · exact False.elim (W1_le_of_low_influence hbdd hW hc0)
      · exact piece3_main hbal hbdd hW_lo (le_of_not_gt hW) hρ0 hρ1

theorem solution :
    HalfOrderQuarterEquality := by
  intro N f ρ hbal hbdd hρ_pos hρ_le
  constructor
  · intro hdef
    by_contra hndict
    have hgt : 0 < deficit ρ f := by
      rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
      · have hρ0 : 0 < -ρ := by linarith
        have hρ1 : -ρ ≤ 1 / 4 := by linarith [(abs_le.mp hρ_le).1]
        have hdef_eq : deficit ρ f = deficit (-ρ) f := by
          unfold deficit
          have h1 : expect (fun x => D (noiseOp ρ f x)) = expect (fun x => D (noiseOp (-ρ) f x)) := by
            have heq : (fun x => D (noiseOp ρ f x)) = fun x => D (noiseOp (-ρ) f (fun i => !x i)) := by
              funext x
              conv_lhs => rw [show ρ = -(-ρ) by ring, noiseOp_neg_rho]
            rw [heq, expect_comp_not (fun x => D (noiseOp (-ρ) f x))]
          rw [h1, abs_neg]
        rw [hdef_eq]
        exact deficit_pos_of_pos_rho hbal hbdd hndict hρ0 hρ1
      · simp at hρ_pos
      · exact deficit_pos_of_pos_rho hbal hbdd hndict hpos (abs_le.mp hρ_le).2
    linarith
  · intro hdict
    exact deficit_eq_zero_of_isDictator hdict
