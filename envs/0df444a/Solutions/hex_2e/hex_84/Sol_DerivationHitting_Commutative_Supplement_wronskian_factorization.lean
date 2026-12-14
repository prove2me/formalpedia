-- Prove2me | solution 1 for DerivationHitting.Commutative.Supplement.wronskian_factorization
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:40:43.43566+00:00
-- url     : https://prove2.me/submissions/377f1364-96c4-4e49-b901-258d91462ce7

import Definitions.hex_f9.hex_d9.Def_DerivationHitting_Commutative_Supplement_WronskianData

open DerivationHitting.Commutative DerivationHitting.Commutative.Supplement

namespace P2M_2e84643b

noncomputable section


open Polynomial in
/-- The quotient-rule derivative does not depend on the representation. -/
theorem rD_eq {F : Type*} [Field F] (p q : Polynomial F) (hq : q ≠ 0) :
    rationalDerivative (algebraMap (Polynomial F) (RatFunc F) p / algebraMap _ _ q) =
      algebraMap _ (RatFunc F) (derivative p * q - p * derivative q) /
        (algebraMap _ (RatFunc F) q) ^ 2 := by
  set a := algebraMap (Polynomial F) (RatFunc F) p / algebraMap _ _ q with ha
  unfold rationalDerivative
  have hQ := a.denom_ne_zero
  have hqa : algebraMap (Polynomial F) (RatFunc F) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hQa : algebraMap (Polynomial F) (RatFunc F) a.denom ≠ 0 := RatFunc.algebraMap_ne_zero hQ
  have hN : algebraMap _ _ a.num / algebraMap _ _ a.denom = a := RatFunc.num_div_denom a
  have hcross : a.num * q = p * a.denom := by
    apply RatFunc.algebraMap_injective F
    rw [map_mul, map_mul]
    have h1 := hN
    rw [ha, div_eq_div_iff hQa hqa] at h1
    exact h1
  have hderiv := congrArg Polynomial.derivative hcross
  simp only [derivative_mul] at hderiv
  rw [div_eq_div_iff (pow_ne_zero 2 hQa) (pow_ne_zero 2 hqa), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (a.denom * q) * hderiv -
    (derivative a.denom * q + a.denom * derivative q) * hcross

theorem rD_def {F : Type*} [Field F] (a : RatFunc F) :
    rationalDerivative a = rationalDerivative
      (algebraMap (Polynomial F) (RatFunc F) a.num / algebraMap _ _ a.denom) := by
  rw [RatFunc.num_div_denom]

theorem rD_zero {F : Type*} [Field F] : rationalDerivative (0 : RatFunc F) = 0 := by
  unfold rationalDerivative
  simp [RatFunc.num_zero]

open Polynomial in
theorem rD_add {F : Type*} [Field F] (a b : RatFunc F) :
    rationalDerivative (a + b) = rationalDerivative a + rationalDerivative b := by
  have hA := a.denom_ne_zero
  have hB := b.denom_ne_zero
  have hAa : algebraMap (Polynomial F) (RatFunc F) a.denom ≠ 0 := RatFunc.algebraMap_ne_zero hA
  have hBa : algebraMap (Polynomial F) (RatFunc F) b.denom ≠ 0 := RatFunc.algebraMap_ne_zero hB
  have hsum : a + b = algebraMap (Polynomial F) (RatFunc F) (a.num * b.denom + b.num * a.denom) /
      algebraMap _ _ (a.denom * b.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom a, ← RatFunc.num_div_denom b]
    rw [div_add_div _ _ hAa hBa]
    simp only [map_add, map_mul]
    ring
  rw [hsum, rD_eq _ _ (mul_ne_zero hA hB), rD_def a, rD_eq _ _ hA, rD_def b, rD_eq _ _ hB]
  simp only [map_add, map_mul, map_sub, derivative_mul]
  field_simp
  ring

open Polynomial in
theorem rD_const_mul {F : Type*} [Field F] (c : F) (a : RatFunc F) :
    rationalDerivative (algebraMap F (RatFunc F) c * a) =
      algebraMap F (RatFunc F) c * rationalDerivative a := by
  have hA := a.denom_ne_zero
  have hAa : algebraMap (Polynomial F) (RatFunc F) a.denom ≠ 0 := RatFunc.algebraMap_ne_zero hA
  have hc : algebraMap F (RatFunc F) c = algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c) := by
    rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]
  have hprod : algebraMap F (RatFunc F) c * a =
      algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c * a.num) / algebraMap _ _ a.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom a]
    rw [hc, map_mul, mul_div_assoc]
  rw [hprod, rD_eq _ _ hA, rD_def a, rD_eq _ _ hA, hc]
  simp only [map_mul, map_sub, derivative_mul, derivative_C, zero_mul, zero_add]
  ring


open MvPolynomial

theorem pderiv_comm' {σ R : Type*} [CommSemiring R] (i j : σ) (p : MvPolynomial σ R) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  ext m
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [show m + Finsupp.single i 1 + Finsupp.single j 1 =
        m + Finsupp.single j 1 + Finsupp.single i 1 by abel]
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hij, if_neg (Ne.symm hij),
      add_zero]
    ring

theorem totalDegree_pderiv_le {σ R : Type*} [CommSemiring R] (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  refine Finset.sup_le (fun m hm => ?_)
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : coeff (m + Finsupp.single i 1) p ≠ 0 := left_ne_zero_of_mul hm
  have h2 := le_totalDegree (mem_support_iff.mpr h1)
  have h3 : ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  show (m.sum fun _ e => e) ≤ p.totalDegree - 1
  omega

theorem totalDegree_pderiv_le' {σ R : Type*} [CommSemiring R] (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree :=
  (totalDegree_pderiv_le i p).trans (Nat.sub_le _ _)

/-- Iterated partial derivative along a word (same as `iteratedPartial`). -/
def dw {σ R : Type*} [CommSemiring R] (w : List σ) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  w.foldl (fun q i => pderiv i q) p

section dwlemmas

variable {σ R : Type*} [CommSemiring R]

@[simp] theorem dw_nil (p : MvPolynomial σ R) : dw [] p = p := rfl

theorem dw_cons (i : σ) (w : List σ) (p : MvPolynomial σ R) :
    dw (i :: w) p = dw w (pderiv i p) := rfl

theorem dw_add (w : List σ) (p q : MvPolynomial σ R) : dw w (p + q) = dw w p + dw w q := by
  induction w generalizing p q with
  | nil => rfl
  | cons i w ih => rw [dw_cons, dw_cons, dw_cons, map_add, ih]

theorem dw_zero (w : List σ) : dw w (0 : MvPolynomial σ R) = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [dw_cons, map_zero, ih]

theorem dw_C_mul (w : List σ) (a : R) (p : MvPolynomial σ R) : dw w (C a * p) = C a * dw w p := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih => rw [dw_cons, dw_cons, pderiv_C_mul, ih]

/-- `dw w` as an additive map. -/
def dwHom (w : List σ) : MvPolynomial σ R →+ MvPolynomial σ R where
  toFun := dw w
  map_zero' := dw_zero w
  map_add' := dw_add w

theorem dw_sum {ι : Type*} (w : List σ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    dw w (∑ k ∈ s, f k) = ∑ k ∈ s, dw w (f k) :=
  map_sum (dwHom (R := R) w) f s

theorem pderiv_dw (j : σ) (w : List σ) (p : MvPolynomial σ R) :
    pderiv j (dw w p) = dw w (pderiv j p) := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih => rw [dw_cons, dw_cons, ih, pderiv_comm']

theorem totalDegree_dw_le (w : List σ) (p : MvPolynomial σ R) :
    (dw w p).totalDegree ≤ p.totalDegree := by
  induction w generalizing p with
  | nil => exact le_rfl
  | cons i w ih => rw [dw_cons]; exact (ih _).trans (totalDegree_pderiv_le' i p)

variable [DecidableEq σ]

/-- The multi-index counting the letters of a word. -/
def cnt (w : List σ) : σ →₀ ℕ := Multiset.toFinsupp (w : Multiset σ)

theorem cnt_nil : cnt ([] : List σ) = 0 := by
  simp [cnt]

theorem cnt_cons (i : σ) (w : List σ) : cnt (i :: w) = cnt w + Finsupp.single i 1 := by
  ext a
  simp only [cnt, Multiset.toFinsupp_apply, Multiset.coe_count, List.count_cons,
    Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : i = a
  · subst h; simp
  · simp [h]

/-- The combinatorial factor in the coefficient formula. -/
def cf : List σ → (σ →₀ ℕ) → ℕ
  | [], _ => 1
  | i :: w, γ => cf w γ * ((γ + cnt w) i + 1)

theorem cf_pos (w : List σ) (γ : σ →₀ ℕ) : 0 < cf w γ := by
  induction w with
  | nil => simp [cf]
  | cons i w ih => simp only [cf]; positivity

theorem coeff_dw (w : List σ) (p : MvPolynomial σ R) (γ : σ →₀ ℕ) :
    coeff γ (dw w p) = (cf w γ : R) * coeff (γ + cnt w) p := by
  induction w generalizing p with
  | nil => simp [cf, cnt_nil]
  | cons i w ih =>
    rw [dw_cons, ih, coeff_pderiv, cf, cnt_cons, ← add_assoc]
    push_cast
    ring

theorem exists_le_of_dw_ne_zero (w : List σ) (p : MvPolynomial σ R) (h : dw w p ≠ 0) :
    ∃ m ∈ p.support, cnt w ≤ m := by
  by_contra hcon
  push Not at hcon
  apply h
  ext γ
  rw [coeff_dw, coeff_zero]
  have : coeff (γ + cnt w) p = 0 := by
    by_contra hne
    exact hcon _ (mem_support_iff.mpr hne) le_add_self
  rw [this, mul_zero]

/-- A word realizing a given multi-index. -/
noncomputable def wd (β : σ →₀ ℕ) : List σ := (Finsupp.toMultiset β).toList

theorem cnt_wd (β : σ →₀ ℕ) : cnt (wd β) = β := by
  rw [cnt, wd, Multiset.coe_toList, Multiset.toFinsupp_eq_iff]

omit [DecidableEq σ] in
theorem wd_zero : wd (0 : σ →₀ ℕ) = [] := by
  simp [wd]

end dwlemmas

section deriv

variable {F : Type*} [Field F] {n : ℕ}

theorem coeff_timeDerivative (h : MvPolynomial (Fin n) (RatFunc F)) (m : Fin n →₀ ℕ) :
    coeff m (timeDerivative h) = rationalDerivative (coeff m h) := by
  classical
  unfold timeDerivative
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm, rD_zero]

theorem timeDerivative_add (p q : MvPolynomial (Fin n) (RatFunc F)) :
    timeDerivative (p + q) = timeDerivative p + timeDerivative q := by
  ext m
  simp only [coeff_add, coeff_timeDerivative, rD_add]

theorem timeDerivative_zero : timeDerivative (0 : MvPolynomial (Fin n) (RatFunc F)) = 0 := by
  ext m
  simp only [coeff_timeDerivative, coeff_zero, rD_zero]

theorem timeDerivative_C_mul (c : F) (p : MvPolynomial (Fin n) (RatFunc F)) :
    timeDerivative (C (algebraMap F (RatFunc F) c) * p) =
      C (algebraMap F (RatFunc F) c) * timeDerivative p := by
  ext m
  simp only [coeff_C_mul, coeff_timeDerivative, rD_const_mul]

theorem pderiv_timeDerivative (i : Fin n) (h : MvPolynomial (Fin n) (RatFunc F)) :
    pderiv i (timeDerivative h) = timeDerivative (pderiv i h) := by
  ext m
  rw [coeff_pderiv, coeff_timeDerivative, coeff_timeDerivative, coeff_pderiv]
  have : ((m i : RatFunc F) + 1) = algebraMap F (RatFunc F) ((m i : F) + 1) := by simp
  rw [this, mul_comm (coeff _ h), rD_const_mul, mul_comm]

theorem linearDerivation_add (b : Fin n → RatFunc F) (p q : MvPolynomial (Fin n) (RatFunc F)) :
    linearDerivation b (p + q) = linearDerivation b p + linearDerivation b q := by
  unfold linearDerivation
  rw [timeDerivative_add]
  simp only [map_add, mul_add, Finset.sum_add_distrib]
  abel

theorem linearDerivation_zero (b : Fin n → RatFunc F) :
    linearDerivation b (0 : MvPolynomial (Fin n) (RatFunc F)) = 0 := by
  unfold linearDerivation
  simp [timeDerivative_zero]

theorem linearDerivation_C_mul (b : Fin n → RatFunc F) (c : F)
    (h : MvPolynomial (Fin n) (RatFunc F)) :
    linearDerivation b (C (algebraMap F (RatFunc F) c) * h) =
      C (algebraMap F (RatFunc F) c) * linearDerivation b h := by
  unfold linearDerivation
  rw [timeDerivative_C_mul, mul_add, Finset.mul_sum]
  refine congrArg (C (algebraMap F (RatFunc F) c) * timeDerivative h + ·) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_C_mul, mul_left_comm]

theorem pderiv_linearDerivation (b : Fin n → RatFunc F) (j : Fin n)
    (h : MvPolynomial (Fin n) (RatFunc F)) :
    pderiv j (linearDerivation b h) = linearDerivation b (pderiv j h) := by
  unfold linearDerivation
  rw [map_add, map_sum, pderiv_timeDerivative]
  refine congrArg (timeDerivative (pderiv j h) + ·) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_C_mul, pderiv_comm']

/-- The derivation as an additive endomorphism. -/
def DH (b : Fin n → RatFunc F) : AddMonoid.End (MvPolynomial (Fin n) (RatFunc F)) where
  toFun := linearDerivation b
  map_zero' := linearDerivation_zero b
  map_add' := linearDerivation_add b

theorem iterate_C_mul (b : Fin n → RatFunc F) (c : F) (m : ℕ)
    (h : MvPolynomial (Fin n) (RatFunc F)) :
    (linearDerivation b)^[m] (C (algebraMap F (RatFunc F) c) * h) =
      C (algebraMap F (RatFunc F) c) * (linearDerivation b)^[m] h := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, linearDerivation_C_mul, ih]

theorem pderiv_iterate (b : Fin n → RatFunc F) (j : Fin n) (m : ℕ)
    (h : MvPolynomial (Fin n) (RatFunc F)) :
    pderiv j ((linearDerivation b)^[m] h) = (linearDerivation b)^[m] (pderiv j h) := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, pderiv_linearDerivation]

theorem iterate_sum (b : Fin n → RatFunc F) (m : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) (RatFunc F)) :
    (linearDerivation b)^[m] (∑ k ∈ s, f k) = ∑ k ∈ s, (linearDerivation b)^[m] (f k) := by
  have : (linearDerivation b)^[m] = ⇑(DH b ^ m) := by
    rw [AddMonoid.End.coe_pow]; rfl
  rw [this, map_sum]

/-- `Λ_m = D^m ∘ rationalPolynomial`. -/
def Lam (b : Fin n → RatFunc F) (m : ℕ) (p : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin n) (RatFunc F) :=
  (linearDerivation b)^[m] (rationalPolynomial p)

theorem pderiv_Lam (b : Fin n → RatFunc F) (m : ℕ) (j : Fin n) (p : MvPolynomial (Fin n) F) :
    pderiv j (Lam b m p) = Lam b m (pderiv j p) := by
  unfold Lam rationalPolynomial
  rw [pderiv_iterate, pderiv_map]

theorem dw_Lam (b : Fin n → RatFunc F) (m : ℕ) (w : List (Fin n)) (p : MvPolynomial (Fin n) F) :
    dw w (Lam b m p) = Lam b m (dw w p) := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih => rw [dw_cons, dw_cons, pderiv_Lam, ih]

theorem Lam_lincomb (b : Fin n → RatFunc F) (m : ℕ) {r : ℕ} (a : Fin r → F)
    (g : Fin r → MvPolynomial (Fin n) F) :
    Lam b m (∑ k, a k • g k) = ∑ k, C (algebraMap F (RatFunc F) (a k)) * Lam b m (g k) := by
  unfold Lam rationalPolynomial
  rw [map_sum, iterate_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_C_mul, map_mul, map_C, iterate_C_mul]

theorem coeff_Lam_mul (b : Fin n → RatFunc F) (m : ℕ) (p : MvPolynomial (Fin n) F)
    (β : Fin n →₀ ℕ) :
    coeff β (Lam b m p) * (cf (wd β) 0 : RatFunc F) = coeff 0 (Lam b m (dw (wd β) p)) := by
  rw [← dw_Lam, coeff_dw, zero_add, cnt_wd, mul_comm]

end deriv

section mainsec

variable {F : Type*} [Field F] {n r : ℕ}

theorem pderiv_mem_partialSpace (f : MvPolynomial (Fin n) F) (i : Fin n)
    {p : MvPolynomial (Fin n) F} (hp : p ∈ partialSpace f) : pderiv i p ∈ partialSpace f := by
  have : (partialSpace f).map (pderiv i).toLinearMap ≤ partialSpace f := by
    rw [partialSpace, Submodule.map_span_le]
    rintro _ ⟨w, rfl⟩
    refine Submodule.subset_span ⟨w ++ [i], ?_⟩
    simp [iteratedPartial, List.foldl_append]
  exact this (Submodule.mem_map_of_mem hp)

theorem dw_mem_partialSpace (f : MvPolynomial (Fin n) F) (w : List (Fin n))
    {p : MvPolynomial (Fin n) F} (hp : p ∈ partialSpace f) : dw w p ∈ partialSpace f := by
  induction w generalizing p with
  | nil => exact hp
  | cons i w ih => rw [dw_cons]; exact ih (pderiv_mem_partialSpace f i hp)

theorem exists_repr (f : MvPolynomial (Fin n) F) (g : Fin r → MvPolynomial (Fin n) F)
    (hg : DegreeCompatibleBasis f g) (β : Fin n →₀ ℕ) (j : Fin r) :
    ∃ c : Fin r → F, (∀ k, c k ≠ 0 → (β = 0 ∧ k = j) ∨ (g k).totalDegree < (g j).totalDegree) ∧
      dw (wd β) (g j) = ∑ k, c k • g k := by
  classical
  by_cases hβ : β = 0
  · subst hβ
    refine ⟨Pi.single j 1, fun k hk => Or.inl ⟨rfl, ?_⟩, ?_⟩
    · by_contra hkj
      exact hk (Pi.single_eq_of_ne hkj 1)
    · rw [wd_zero, dw_nil]
      simp [Pi.single_apply]
  · obtain ⟨i, w', hw⟩ : ∃ i w', wd β = i :: w' := by
      cases h : wd β with
      | nil => exact absurd (by rw [← cnt_wd β, h, cnt_nil]) hβ
      | cons i w' => exact ⟨i, w', rfl⟩
    have hgj : g j ∈ partialSpace f := by
      rw [← hg.2.1]; exact Submodule.subset_span ⟨j, rfl⟩
    by_cases hdeg : (g j).totalDegree = 0
    · refine ⟨0, fun k hk => absurd rfl hk, ?_⟩
      rw [hw, dw_cons]
      have : pderiv i (g j) = 0 := by
        rw [totalDegree_eq_zero_iff_eq_C.mp hdeg, pderiv_C]
      rw [this, dw_zero]; simp
    · have hpS : dw (wd β) (g j) ∈ partialSpace f := dw_mem_partialSpace f _ hgj
      have hpdeg : (dw (wd β) (g j)).totalDegree ≤ (g j).totalDegree - 1 := by
        rw [hw, dw_cons]; exact (totalDegree_dw_le w' _).trans (totalDegree_pderiv_le i (g j))
      have hspan := (hg.2.2.2 ((g j).totalDegree - 1) _).mp ⟨hpS, hpdeg⟩
      have hset : {q | ∃ k, g k = q ∧ (g k).totalDegree ≤ (g j).totalDegree - 1} =
          g '' {k | (g k).totalDegree ≤ (g j).totalDegree - 1} := by
        ext q
        constructor
        · rintro ⟨k, rfl, hk⟩; exact ⟨k, hk, rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact ⟨k, rfl, hk⟩
      rw [hset, Finsupp.mem_span_image_iff_linearCombination] at hspan
      obtain ⟨l, hl, hlp⟩ := hspan
      refine ⟨l, fun k hk => Or.inr ?_, ?_⟩
      · have h1 := (Finsupp.mem_supported' F l).mp hl k
        by_contra hlt
        exact hk (h1 (by show ¬ ((g k).totalDegree ≤ (g j).totalDegree - 1); omega))
      · rw [← hlp, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
        intro k; simp

theorem main [CharZero F] (f : MvPolynomial (Fin n) F) (g : Fin r → MvPolynomial (Fin n) F)
    (hg : DegreeCompatibleBasis f g) (b : Fin n → RatFunc F) :
    ∃ (R : Matrix (Fin r) (Fin r) (RatFunc F))
      (H : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F)),
      derivationWronskianMatrix b g =
        R.map MvPolynomial.C * H.map rationalPolynomial ∧
      (∀ i j, j < i → H i j = 0) ∧ (∀ i, H i i = 1) := by
  classical
  choose a ha_supp ha_eq using exists_repr f g hg
  have hli := hg.1
  have ha_zero : ∀ β j, dw (wd β) (g j) = 0 → ∀ k, a β j k = 0 := by
    intro β j h0
    have h1 := ha_eq β j
    rw [h0] at h1
    exact Fintype.linearIndependent_iff.mp hli (a β j) h1.symm
  have ha0 : ∀ j k, a 0 j k = if k = j then 1 else 0 := by
    intro j k
    have h1 := ha_eq 0 j
    rw [wd_zero, dw_nil] at h1
    have h2 : ∑ k, (a 0 j k - (if k = j then 1 else 0)) • g k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← h1, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h2 k)
  have hS : ∀ β j, β ∉ (g j).support.biUnion (fun m => Finset.Icc 0 m) → ∀ k, a β j k = 0 := by
    intro β j hβ
    apply ha_zero
    by_contra hne
    obtain ⟨m, hm, hle⟩ := exists_le_of_dw_ne_zero (wd β) (g j) hne
    rw [cnt_wd] at hle
    exact hβ (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_Icc.mpr ⟨zero_le, hle⟩⟩)
  have hcβ : ∀ β : Fin n →₀ ℕ, ((cf (wd β) 0 : ℕ) : F) ≠ 0 :=
    fun β => Nat.cast_ne_zero.mpr (cf_pos _ _).ne'
  obtain ⟨H, hHcoeff⟩ : ∃ H : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F),
      ∀ k j β, coeff β (H k j) = a β j k / ((cf (wd β) 0 : ℕ) : F) := by
    refine ⟨fun k j => ∑ β ∈ (g j).support.biUnion (fun m => Finset.Icc 0 m),
      monomial β (a β j k / ((cf (wd β) 0 : ℕ) : F)), ?_⟩
    intro k j β
    simp only [coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [hS β j h k, zero_div]
  refine ⟨Matrix.of fun m k => coeff 0 (derivationWronskianMatrix b g m k), H, ?_, ?_, ?_⟩
  · refine Matrix.ext fun m j => ?_
    refine MvPolynomial.ext _ _ fun β => ?_
    have hc : ((cf (wd β) 0 : ℕ) : RatFunc F) ≠ 0 := by
      rw [← map_natCast (algebraMap F (RatFunc F))]
      exact (map_ne_zero _).mpr (hcβ β)
    apply mul_right_cancel₀ hc
    have hL : coeff β (derivationWronskianMatrix b g m j) * ((cf (wd β) 0 : ℕ) : RatFunc F) =
        ∑ k, algebraMap F (RatFunc F) (a β j k) *
          coeff 0 (derivationWronskianMatrix b g m k) := by
      change coeff β (Lam b m.val (g j)) * _ = _
      rw [coeff_Lam_mul, ha_eq β j, Lam_lincomb, coeff_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul]
      rfl
    rw [hL, Matrix.mul_apply, coeff_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = coeff β (C (coeff 0 (derivationWronskianMatrix b g m k)) *
      rationalPolynomial (H k j)) * _
    rw [coeff_C_mul, rationalPolynomial, coeff_map, hHcoeff, map_div₀, map_natCast]
    field_simp
  · intro k j hjk
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [hHcoeff, coeff_zero]
    have : a β j k = 0 := by
      by_contra hne
      rcases ha_supp β j k hne with ⟨_, hkj⟩ | hlt
      · exact absurd hkj (ne_of_gt hjk)
      · have := hg.2.2.1 j k hjk.le; omega
    rw [this, zero_div]
  · intro j
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [hHcoeff, coeff_one]
    by_cases hβ : β = 0
    · subst hβ
      rw [ha0, if_pos rfl, if_pos rfl]
      simp [wd_zero, cf]
    · rw [if_neg (Ne.symm hβ)]
      have : a β j j = 0 := by
        by_contra hne
        rcases ha_supp β j j hne with ⟨h0, _⟩ | hlt
        · exact hβ h0
        · exact lt_irrefl _ hlt
      rw [this, zero_div]

end mainsec

end

end P2M_2e84643b

theorem solution {F : Type*} [Field F] [CharZero F] {n r : ℕ}
    (f : MvPolynomial (Fin n) F) (g : Fin r → MvPolynomial (Fin n) F)
    (hg : DegreeCompatibleBasis f g) (b : Fin n → RatFunc F) :
    ∃ (R : Matrix (Fin r) (Fin r) (RatFunc F))
      (H : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F)),
      derivationWronskianMatrix b g =
        R.map MvPolynomial.C * H.map rationalPolynomial ∧
      (∀ i j, j < i → H i j = 0) ∧ (∀ i, H i i = 1) :=
  P2M_2e84643b.main f g hg b
