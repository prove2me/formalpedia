-- Prove2me | solution 1 for SymQStab.Nine.convexEvenLift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:53:14.287896+00:00
-- url     : https://prove2.me/submissions/1caa31d5-2abd-4411-91f4-71974fd0132b

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

private lemma F9_neg (t : ℝ) : F9 (-t) = F9 t := by
  unfold F9; ring

private lemma F9_nonneg (t : ℝ) : 0 ≤ F9 t := by
  unfold F9; positivity

private lemma F9_le_one {t : ℝ} (ht : |t| ≤ 1) : F9 t ≤ F9 1 := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  have ht4 : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg (t ^ 2)]
  have ht6 : t ^ 6 ≤ 1 := by nlinarith [sq_nonneg (t ^ 2)]
  have ht8 : t ^ 8 ≤ 1 := by nlinarith [sq_nonneg (t ^ 4)]
  unfold F9; linarith

private lemma expect_F9_abs_rho {N : ℕ} (f : (Fin N → Bool) → ℝ) (ρ : ℝ) :
    expect (fun x => F9 (noiseOp ρ f x)) = expect (fun x => F9 (noiseOp |ρ| f x)) := by
  have hker : ∀ x y : Fin N → Bool, noiseKernel (-ρ) x y = noiseKernel ρ (fun i => !x i) y := by
    intro x y; unfold noiseKernel
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] <;> ring
  have hop : ∀ x : Fin N → Bool, noiseOp (-ρ) f x = noiseOp ρ f (fun i => !x i) := by
    intro x; unfold noiseOp; exact Finset.sum_congr rfl fun y _ => by rw [hker]
  have hneg : expect (fun x => F9 (noiseOp (-ρ) f x)) = expect (fun x => F9 (noiseOp ρ f x)) := by
    unfold expect
    have hsum : (∑ x : Fin N → Bool, F9 (noiseOp (-ρ) f x)) =
        ∑ x : Fin N → Bool, F9 (noiseOp ρ f (fun i => !x i)) :=
      Finset.sum_congr rfl fun x _ => by rw [hop x]
    rw [hsum]
    let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
      { toFun := fun x i => !x i, invFun := fun x i => !x i,
        left_inv := fun x => by ext i; simp, right_inv := fun x => by ext i; simp }
    congr 1; exact Fintype.sum_equiv e (fun x => F9 (noiseOp ρ f (e x))) (fun x => F9 (noiseOp ρ f x)) (fun _ => rfl)
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, hneg]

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

private lemma noiseOp_coord {N : ℕ} (ρ : ℝ) (i : Fin N) (x : Fin N → Bool) :
    noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x = if x i then ρ else -ρ := by
  unfold noiseOp noiseKernel
  have hterm : ∀ y : Fin N → Bool,
      (∏ j, if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y i then (1 : ℝ) else -1) =
      ∏ j, (if j = i then (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y j then (1 : ℝ) else -1)
            else (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2)) := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2)
      (Finset.mem_univ i)]
    symm
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => if j = i then (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y j then (1 : ℝ) else -1)
                else (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2))
      (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        if j = i then (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y j then (1 : ℝ) else -1)
        else (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2)) =
        ∏ j ∈ Finset.univ.erase i, (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1]
    rw [hrest]
    ring
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (j : Fin N) (b : Bool) =>
    if j = i then (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2) * (if b then (1 : ℝ) else -1)
    else (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2))).symm
  rw [hps]
  rw [Finset.prod_eq_single i]
  · simp only [↓reduceIte, Fintype.sum_bool]
    cases x i <;> simp <;> ring
  · intro j _ hji
    simp only [hji, ↓reduceIte, Fintype.sum_bool]
    cases x j <;> simp <;> ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma dictator_F9_value {N : ℕ} {f : (Fin N → Bool) → ℝ} (ρ : ℝ) (hdict : IsDictator f) :
    expect (fun x => F9 (noiseOp ρ f x)) = F9 |ρ| := by
  rcases hdict with ⟨i, hi | hi⟩
  · have hf : f = fun y => if y i then (1 : ℝ) else -1 := funext hi
    rw [hf]
    have hop : ∀ x, F9 (noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x) = F9 |ρ| := by
      intro x
      rw [noiseOp_coord ρ i x]
      rcases le_or_gt 0 ρ with h | h
      · rw [abs_of_nonneg h]; cases x i <;> simp [F9_neg]
      · rw [abs_of_neg h]; cases x i <;> simp [F9_neg]
    unfold expect
    simp only [hop, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    push_cast; field_simp
  · have hf : f = fun y => -(if y i then (1 : ℝ) else -1) := by
      ext y; rw [hi y]; cases y i <;> norm_num
    rw [hf]
    have hop : ∀ x, noiseOp ρ (fun y => -(if y i then (1 : ℝ) else -1)) x =
        -(noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x) := by
      intro x; unfold noiseOp; simp [Finset.sum_neg_distrib]
    have hsq : ∀ x, F9 (noiseOp ρ (fun y => -(if y i then (1 : ℝ) else -1)) x) = F9 |ρ| := by
      intro x
      rw [hop x, F9_neg, noiseOp_coord ρ i x]
      rcases le_or_gt 0 ρ with h | h
      · rw [abs_of_nonneg h]; cases x i <;> simp [F9_neg]
      · rw [abs_of_neg h]; cases x i <;> simp [F9_neg]
    unfold expect
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    push_cast; field_simp

private lemma noiseOp_inv {N : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ⁻¹ (noiseOp ρ f) x = f x := by
  unfold noiseOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum : ∀ z : Fin N → Bool,
      (∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * (noiseKernel ρ y z * f z)) =
        (if x = z then f z else 0) := by
    intro z
    have hmul : (∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * (noiseKernel ρ y z * f z)) =
        (∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * noiseKernel ρ y z) * f z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hmul]
    have hker : ∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * noiseKernel ρ y z =
        if x = z then 1 else 0 := by
      unfold noiseKernel
      have hprod : ∀ y : Fin N → Bool,
          (∏ i, if x i = y i then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
          (∏ i, if y i = z i then (1 + ρ) / 2 else (1 - ρ) / 2) =
          ∏ i, (if x i = y i then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
               (if y i = z i then (1 + ρ) / 2 else (1 - ρ) / 2) := fun y =>
        Finset.prod_mul_distrib.symm
      simp_rw [hprod]
      have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
        (if x i = b then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
        (if b = z i then (1 + ρ) / 2 else (1 - ρ) / 2))).symm
      rw [hps]
      have hcoord : ∀ i : Fin N,
          (∑ b : Bool, (if x i = b then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
                       (if b = z i then (1 + ρ) / 2 else (1 - ρ) / 2)) =
          (if x i = z i then 1 else 0) := by
        intro i
        rw [Fintype.sum_bool]
        cases hx : x i <;> cases hz : z i <;> simp [hx, hz] <;> field_simp <;> ring
      simp_rw [hcoord]
      by_cases hxz : x = z
      · subst hxz; simp
      · rw [if_neg hxz]
        have hne : ∃ i, x i ≠ z i := by
          by_contra h; push_neg at h; exact hxz (funext h)
        obtain ⟨i, hi⟩ := hne
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hker]
    split_ifs <;> simp
  simp_rw [hsum]
  simp

private lemma noiseOp_injective {N : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) :
    Function.Injective (noiseOp ρ : ((Fin N → Bool) → ℝ) → ((Fin N → Bool) → ℝ)) := by
  intro f g hfg
  ext x
  calc f x = noiseOp ρ⁻¹ (noiseOp ρ f) x := (noiseOp_inv hρ f x).symm
    _ = noiseOp ρ⁻¹ (noiseOp ρ g) x := by rw [hfg]
    _ = g x := noiseOp_inv hρ g x

private lemma pow_two_mul_convex_ineq (k : ℕ) {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ (2 * k) ≤ a * u ^ (2 * k) + b * v ^ (2 * k) := by
  have hconv := (convexOn_pow (2 * k)).2 (Set.mem_Ici.mpr (abs_nonneg u))
    (Set.mem_Ici.mpr (abs_nonneg v)) ha hb hab
  simp only [smul_eq_mul] at hconv
  have h1 : (a * u + b * v) ^ (2 * k) = |a * u + b * v| ^ (2 * k) := by
    rw [pow_mul, pow_mul, sq_abs]
  have h2 : |a * u + b * v| ^ (2 * k) ≤ (a * |u| + b * |v|) ^ (2 * k) := by
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ (2 * k)
    calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hu : |u| ^ (2 * k) = u ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
  have hv : |v| ^ (2 * k) = v ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
  rw [h1]
  refine h2.trans (hconv.trans ?_)
  rw [hu, hv]

private lemma sq_strict_convex_ineq {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (huv : u ≠ v) :
    (a * u + b * v) ^ 2 < a * u ^ 2 + b * v ^ 2 := by
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    have ha' : a - a ^ 2 = a * b := by nlinarith
    have hb' : b - b ^ 2 = a * b := by nlinarith
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = (a - a ^ 2) * u ^ 2 + (b - b ^ 2) * v ^ 2 - 2 * a * b * (u * v) := by ring
      _ = a * b * (u - v) ^ 2 := by rw [ha', hb']; ring
  have hpos : 0 < a * b * (u - v) ^ 2 := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
  linarith

private lemma F9_strict_convex_ineq {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (huv : u ≠ v) :
    F9 (a * u + b * v) < a * F9 u + b * F9 v := by
  have h2 := sq_strict_convex_ineq ha hb hab huv
  have h4 := pow_two_mul_convex_ineq 2 (u := u) (v := v) ha.le hb.le hab
  have h6 := pow_two_mul_convex_ineq 3 (u := u) (v := v) ha.le hb.le hab
  have h8 := pow_two_mul_convex_ineq 4 (u := u) (v := v) ha.le hb.le hab
  norm_num at h4 h6 h8
  unfold F9
  linarith

private lemma F9_convex_ineq {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    F9 (a * u + b * v) ≤ a * F9 u + b * F9 v := by
  have h2 := pow_two_mul_convex_ineq 1 (u := u) (v := v) ha hb hab
  have h4 := pow_two_mul_convex_ineq 2 (u := u) (v := v) ha hb hab
  have h6 := pow_two_mul_convex_ineq 3 (u := u) (v := v) ha hb hab
  have h8 := pow_two_mul_convex_ineq 4 (u := u) (v := v) ha hb hab
  norm_num at h2 h4 h6 h8
  unfold F9
  linarith

private lemma expect_F9_noiseOp_convex {N : ℕ} (ρ : ℝ) (f₁ f₂ : (Fin N → Bool) → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    expect (fun x => F9 (noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x)) ≤
      a * expect (fun x => F9 (noiseOp ρ f₁ x)) + b * expect (fun x => F9 (noiseOp ρ f₂ x)) := by
  have hop : ∀ x, noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x =
      a * noiseOp ρ f₁ x + b * noiseOp ρ f₂ x := by
    intro x
    unfold noiseOp
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun y _ => by ring
  unfold expect
  have hsum : ∑ x, F9 (noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x) ≤
      a * ∑ x, F9 (noiseOp ρ f₁ x) + b * ∑ x, F9 (noiseOp ρ f₂ x) := by
    calc ∑ x, F9 (noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x)
        = ∑ x, F9 (a * noiseOp ρ f₁ x + b * noiseOp ρ f₂ x) :=
            Finset.sum_congr rfl fun x _ => by rw [hop x]
      _ ≤ ∑ x, (a * F9 (noiseOp ρ f₁ x) + b * F9 (noiseOp ρ f₂ x)) :=
            Finset.sum_le_sum fun x _ => F9_convex_ineq ha hb hab
      _ = a * ∑ x, F9 (noiseOp ρ f₁ x) + b * ∑ x, F9 (noiseOp ρ f₂ x) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [div_le_iff₀ h2N]
  have hdiv1 : a * ((∑ x, F9 (noiseOp ρ f₁ x)) / 2 ^ N) * 2 ^ N = a * ∑ x, F9 (noiseOp ρ f₁ x) := by
    field_simp
  have hdiv2 : b * ((∑ x, F9 (noiseOp ρ f₂ x)) / 2 ^ N) * 2 ^ N = b * ∑ x, F9 (noiseOp ρ f₂ x) := by
    field_simp
  linarith [add_mul (a * ((∑ x, F9 (noiseOp ρ f₁ x)) / 2 ^ N))
    (b * ((∑ x, F9 (noiseOp ρ f₂ x)) / 2 ^ N)) ((2 : ℝ) ^ N)]

private lemma sum_pm_one_ne_zero {α : Type*} [DecidableEq α] {s : Finset α}
    (hodd : Odd s.card) {f : α → ℝ} (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    1 ≤ |∑ x ∈ s, f x| := by
  let s₁ := s.filter (fun x => f x = 1)
  let s₂ := s.filter (fun x => f x = -1)
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [s₁, s₂, Finset.mem_filter] at hx1 hx2
    linarith
  have hunion : s₁ ∪ s₂ = s := by
    ext x
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hf x hx with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hcard : s₁.card + s₂.card = s.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum : ∑ x ∈ s, f x = (s₁.card : ℝ) - (s₂.card : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hs1 : ∑ x ∈ s₁, f x = (s₁.card : ℝ) := by
      calc ∑ x ∈ s₁, f x = ∑ _x ∈ s₁, (1 : ℝ) :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = (s₁.card : ℝ) := by simp
    have hs2 : ∑ x ∈ s₂, f x = -(s₂.card : ℝ) := by
      calc ∑ x ∈ s₂, f x = ∑ _x ∈ s₂, (-1 : ℝ) :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = -(s₂.card : ℝ) := by simp
    rw [hs1, hs2]; ring
  have hne : s₁.card ≠ s₂.card := by
    intro heq
    rw [heq, ← two_mul] at hcard
    rcases hodd with ⟨m, hm⟩
    omega
  rw [hsum]
  have hcast : ((s₁.card : ℤ) - (s₂.card : ℤ)) ≠ 0 := by omega
  have habs_int : (1 : ℤ) ≤ |(s₁.card : ℤ) - (s₂.card : ℤ)| := Int.one_le_abs hcast
  exact_mod_cast habs_int

theorem solution :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ) →
    ((∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|) ∧
     (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (expect (fun x => F9 (noiseOp ρ f x)) = F9 |ρ| ↔ IsDictator f))) := by
  intro hstrict
  have hbool_weak : Q9AtNineBoolean := by
    intro N f ρ hbal hbool hρ
    rw [expect_F9_abs_rho]
    rcases eq_or_lt_of_le (abs_nonneg ρ) with h0 | hpos
    · rw [← h0]
      have hker0 : ∀ x y : Fin N → Bool, noiseKernel 0 x y = (1 / 2) ^ N := by
        intro x y; unfold noiseKernel; simp
      have hop0 : ∀ x : Fin N → Bool, noiseOp 0 f x = 0 := by
        intro x; unfold noiseOp
        simp only [hker0, ← Finset.mul_sum]
        have hb : ∑ y, f y = 0 := hbal
        simp [hb]
      unfold expect
      have hF0 : F9 0 = 0 := by unfold F9; norm_num
      simp [hop0, hF0]
    · rcases eq_or_lt_of_le hρ with h1 | hlt1
      · rw [h1]
        have hbdd : IsBounded f := fun x => by rcases hbool x with h | h <;> simp [h]
        have hle1 : ∀ x, F9 (noiseOp 1 f x) ≤ F9 1 := fun x => F9_le_one (abs_noiseOp_le_one (by norm_num) hbdd x)
        unfold expect
        have hsum : ∑ x, F9 (noiseOp 1 f x) ≤ ∑ _x : Fin N → Bool, F9 1 :=
          Finset.sum_le_sum fun x _ => hle1 x
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul] at hsum
        have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        rw [div_le_iff₀ h2N]
        push_cast at hsum; linarith
      · by_cases hdict : IsDictator f
        · have hd := dictator_F9_value |ρ| hdict
          rw [abs_abs] at hd
          exact hd.le
        · exact (hstrict N f |ρ| hbal hbool hdict hpos hlt1).le
  have hbdd_weak : Q9AtNineBounded := by
    intro N f ρ hbal hbdd hρ
    by_cases hN0 : N = 0
    · subst hN0
      have hf0 : ∀ x, f x = 0 := by
        intro x
        have hsub : ∀ y : Fin 0 → Bool, y = x := fun y => Subsingleton.elim y x
        have hsum : ∑ y : Fin 0 → Bool, f y = f x := by
          rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
          intro y _ hyx; exact absurd (hsub y) hyx
        have := hbal; unfold IsBalanced at this; linarith
      have hop0 : ∀ x, noiseOp ρ f x = 0 := fun x => by unfold noiseOp; simp [hf0]
      unfold expect
      have hF0 : F9 0 = 0 := by unfold F9; norm_num
      simp [hop0, hF0]; exact F9_nonneg |ρ|
    have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN0
    let countNonBool : ((Fin N → Bool) → ℝ) → ℕ :=
      fun g => (Finset.univ.filter (fun x => |g x| < 1)).card
    have hind : ∀ k : ℕ, ∀ g : (Fin N → Bool) → ℝ,
        countNonBool g ≤ k → IsBalanced g → IsBounded g →
        expect (fun x => F9 (noiseOp ρ g x)) ≤ F9 |ρ| := by
      intro k
      induction k with
      | zero =>
        intro g hk hg_bal hg_bdd
        have hk0 : countNonBool g = 0 := Nat.eq_zero_of_le_zero hk
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hk0
        have hg_bool : IsBoolean g := by
          intro x
          have h1 : ¬ (|g x| < 1) := hk0 (Finset.mem_univ x)
          exact abs_eq (by norm_num) |>.mp (le_antisymm (hg_bdd x) (not_lt.mp h1))
        exact hbool_weak N g ρ hg_bal hg_bool hρ
      | succ k ih =>
        intro g hk hg_bal hg_bdd
        by_cases hle : countNonBool g ≤ k
        · exact ih g hle hg_bal hg_bdd
        have hcard_eq : countNonBool g = k + 1 :=
          Nat.le_antisymm hk (Nat.succ_le_of_lt (Nat.not_le.mp hle))
        have hne_empty : (Finset.univ.filter (fun x => |g x| < 1)).Nonempty := by
          rw [← Finset.card_pos]; change 0 < countNonBool g; rw [hcard_eq]; exact Nat.succ_pos k
        obtain ⟨x₁, hx₁_mem⟩ := hne_empty
        have hx₁ : |g x₁| < 1 := (Finset.mem_filter.mp hx₁_mem).2
        have hex₂ : ∃ x₂, x₂ ≠ x₁ ∧ |g x₂| < 1 := by
          by_contra hno; push_neg at hno
          let s := Finset.univ.erase x₁
          have hs_odd : Odd s.card := by
            have hsc : s.card = 2 ^ N - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ,
                  Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            rw [hsc]
            have hpow_even : Even (2 ^ N) := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN_pos
              rw [pow_succ']; exact ⟨2 ^ m, by ring⟩
            rcases hpow_even with ⟨m, hm⟩
            have hm_pos : 1 ≤ m := by have : 2 ≤ 2 ^ N := Nat.le_self_pow hN0 2; omega
            refine ⟨m - 1, ?_⟩; omega
          have hs_pm : ∀ x ∈ s, g x = 1 ∨ g x = -1 := fun x hx =>
            (abs_eq (by norm_num)).mp (le_antisymm (hg_bdd x) (hno x (Finset.mem_erase.mp hx).1))
          have hsum_ge : 1 ≤ |∑ x ∈ s, g x| := sum_pm_one_ne_zero hs_odd hs_pm
          have hsum_eq : ∑ x ∈ s, g x = -g x₁ := by
            have := Finset.add_sum_erase Finset.univ g (Finset.mem_univ x₁)
            have hbal' : ∑ x, g x = 0 := hg_bal; linarith
          rw [hsum_eq, abs_neg] at hsum_ge; linarith
        obtain ⟨x₂, hx₂_ne, hx₂⟩ := hex₂
        let t_p := min (1 - g x₁) (1 + g x₂)
        let t_m := min (1 + g x₁) (1 - g x₂)
        have htp_pos : 0 < t_p := lt_min (by linarith [(abs_lt.mp hx₁).2]) (by linarith [(abs_lt.mp hx₂).1])
        have htm_pos : 0 < t_m := lt_min (by linarith [(abs_lt.mp hx₁).1]) (by linarith [(abs_lt.mp hx₂).2])
        let d : (Fin N → Bool) → ℝ := fun x => if x = x₁ then 1 else if x = x₂ then -1 else 0
        let g_p : (Fin N → Bool) → ℝ := fun x => g x + t_p * d x
        let g_m : (Fin N → Bool) → ℝ := fun x => g x - t_m * d x
        have hd_sum : ∑ x, d x = 0 := by
          have h1 : ∑ x, d x = d x₁ + ∑ x ∈ Finset.univ.erase x₁, d x :=
            (Finset.add_sum_erase Finset.univ d (Finset.mem_univ x₁)).symm
          have h2 : ∑ x ∈ Finset.univ.erase x₁, d x = d x₂ := by
            rw [Finset.sum_eq_single_of_mem x₂ (Finset.mem_erase.mpr ⟨hx₂_ne, Finset.mem_univ x₂⟩)]
            intro x hx hxx₂; simp [d, (Finset.mem_erase.mp hx).1, hxx₂]
          have hd1 : d x₁ = 1 := by simp [d]
          have hd2 : d x₂ = -1 := by simp [d, hx₂_ne]
          linarith
        have hgp_bal : IsBalanced g_p := by
          unfold IsBalanced; simp only [g_p, Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, mul_zero, add_zero]; exact hg_bal
        have hgm_bal : IsBalanced g_m := by
          unfold IsBalanced; simp only [g_m, Finset.sum_sub_distrib, ← Finset.mul_sum, hd_sum, mul_zero, sub_zero]; exact hg_bal
        have hgp_bdd : IsBounded g_p := by
          intro x
          by_cases h1 : x = x₁
          · subst h1; have := min_le_left (1 - g x) (1 + g x₂); have := htp_pos.le
            have hx1b := abs_le.mp (hg_bdd x); rw [abs_le]; simp only [g_p, d, ↓reduceIte, mul_one]
            exact ⟨by linarith, by linarith⟩
          · by_cases h2 : x = x₂
            · subst h2; have := min_le_right (1 - g x₁) (1 + g x); have := htp_pos.le
              have hx2b := abs_le.mp (hg_bdd x); rw [abs_le]; simp only [g_p, d, h1, ↓reduceIte, mul_neg, mul_one]
              exact ⟨by linarith, by linarith⟩
            · simp only [g_p, d, h1, h2, ↓reduceIte, mul_zero, add_zero]; exact hg_bdd x
        have hgm_bdd : IsBounded g_m := by
          intro x
          by_cases h1 : x = x₁
          · subst h1; have := min_le_left (1 + g x) (1 - g x₂); have := htm_pos.le
            have hx1b := abs_le.mp (hg_bdd x); rw [abs_le]; simp only [g_m, d, ↓reduceIte, mul_one]
            exact ⟨by linarith, by linarith⟩
          · by_cases h2 : x = x₂
            · subst h2; have := min_le_right (1 + g x₁) (1 - g x); have := htm_pos.le
              have hx2b := abs_le.mp (hg_bdd x); rw [abs_le]; simp only [g_m, d, h1, ↓reduceIte, mul_neg, mul_one]
              exact ⟨by linarith, by linarith⟩
            · simp only [g_m, d, h1, h2, ↓reduceIte, mul_zero, sub_zero]; exact hg_bdd x
        have hgp_card : countNonBool g_p ≤ k := by
          have hsub : Finset.univ.filter (fun x => |g_p x| < 1) ⊂ Finset.univ.filter (fun x => |g x| < 1) := by
            rw [Finset.ssubset_iff_of_subset]
            · rcases le_total (1 - g x₁) (1 + g x₂) with hmin | hmin
              · refine ⟨x₁, hx₁_mem, ?_⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, g_p, d, ↓reduceIte, mul_one]
                have hme : t_p = 1 - g x₁ := min_eq_left hmin; rw [hme]; norm_num
              · refine ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, hx₂⟩, ?_⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, g_p, d, hx₂_ne, ↓reduceIte, mul_neg, mul_one]
                have hme : t_p = 1 + g x₂ := min_eq_right hmin; rw [hme]; norm_num
            · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              by_cases h1 : x = x₁
              · subst h1; exact hx₁
              · by_cases h2 : x = x₂
                · subst h2; exact hx₂
                · simpa [g_p, d, h1, h2] using hx
          have hlt := Finset.card_lt_card hsub; change countNonBool g_p < countNonBool g at hlt; omega
        have hgm_card : countNonBool g_m ≤ k := by
          have hsub : Finset.univ.filter (fun x => |g_m x| < 1) ⊂ Finset.univ.filter (fun x => |g x| < 1) := by
            rw [Finset.ssubset_iff_of_subset]
            · rcases le_total (1 + g x₁) (1 - g x₂) with hmin | hmin
              · refine ⟨x₁, hx₁_mem, ?_⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, g_m, d, ↓reduceIte, mul_one]
                have hme : t_m = 1 + g x₁ := min_eq_left hmin; rw [hme]; norm_num
              · refine ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, hx₂⟩, ?_⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, g_m, d, hx₂_ne, ↓reduceIte, mul_neg, mul_one]
                have hme : t_m = 1 - g x₂ := min_eq_right hmin; rw [hme]; norm_num
            · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              by_cases h1 : x = x₁
              · subst h1; exact hx₁
              · by_cases h2 : x = x₂
                · subst h2; exact hx₂
                · simpa [g_m, d, h1, h2] using hx
          have hlt := Finset.card_lt_card hsub; change countNonBool g_m < countNonBool g at hlt; omega
        have ihp := ih g_p hgp_card hgp_bal hgp_bdd
        have ihm := ih g_m hgm_card hgm_bal hgm_bdd
        let α := t_m / (t_p + t_m)
        let β := t_p / (t_p + t_m)
        have hsum_pos : 0 < t_p + t_m := add_pos htp_pos htm_pos
        have hα : 0 ≤ α := div_nonneg htm_pos.le hsum_pos.le
        have hβ : 0 ≤ β := div_nonneg htp_pos.le hsum_pos.le
        have hαβ : α + β = 1 := by dsimp [α, β]; have hne : t_p + t_m ≠ 0 := hsum_pos.ne'; field_simp; ring
        have hg_comb : g = fun x => α * g_p x + β * g_m x := by
          ext x; dsimp [α, β, g_p, g_m]; have hne : t_p + t_m ≠ 0 := hsum_pos.ne'; field_simp; ring
        have hconv := expect_F9_noiseOp_convex ρ g_p g_m hα hβ hαβ
        rw [← hg_comb] at hconv
        calc expect (fun x => F9 (noiseOp ρ g x))
            ≤ α * expect (fun x => F9 (noiseOp ρ g_p x)) + β * expect (fun x => F9 (noiseOp ρ g_m x)) := hconv
          _ ≤ α * F9 |ρ| + β * F9 |ρ| :=
              add_le_add (mul_le_mul_of_nonneg_left ihp hα) (mul_le_mul_of_nonneg_left ihm hβ)
          _ = F9 |ρ| := by rw [← add_mul, hαβ, one_mul]
    exact hind (countNonBool f) f le_rfl hbal hbdd
  refine ⟨hbdd_weak, ?_⟩
  intro N f ρ hbal hbdd hρ_pos hρ_lt
  constructor
  · intro heq
    by_contra hndict
    by_cases hbool : IsBoolean f
    · have hlt : expect (fun x => F9 (noiseOp ρ f x)) < F9 |ρ| := by
        rw [expect_F9_abs_rho]
        exact hstrict N f |ρ| hbal hbool hndict hρ_pos hρ_lt
      linarith
    · by_cases hN0 : N = 0
      · subst hN0
        have hf0 : ∀ x, f x = 0 := by
          intro x
          have hsub : ∀ y : Fin 0 → Bool, y = x := fun y => Subsingleton.elim y x
          have hsum : ∑ y : Fin 0 → Bool, f y = f x := by
            rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
            intro y _ hyx; exact absurd (hsub y) hyx
          have := hbal; unfold IsBalanced at this; linarith
        have hop0 : ∀ x, noiseOp ρ f x = 0 := fun x => by unfold noiseOp; simp [hf0]
        unfold expect at heq
        have hF0 : F9 0 = 0 := by unfold F9; norm_num
        simp only [hop0, hF0, Finset.sum_const_zero, zero_div] at heq
        have hFpos : 0 < F9 |ρ| := by
          unfold F9
          have h1 : 0 < 36 * |ρ| ^ 2 := by positivity
          have h2 : 0 ≤ 126 * |ρ| ^ 4 + 84 * |ρ| ^ 6 + 9 * |ρ| ^ 8 := by positivity
          linarith
        linarith
      · have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN0
        have hex1 : ∃ x₁, |f x₁| < 1 := by
          by_contra hno; push_neg at hno; apply hbool; intro x
          exact (abs_eq (by norm_num)).mp (le_antisymm (hbdd x) (hno x))
        obtain ⟨x₁, hx₁⟩ := hex1
        have hex₂ : ∃ x₂, x₂ ≠ x₁ ∧ |f x₂| < 1 := by
          by_contra hno; push_neg at hno
          let s := Finset.univ.erase x₁
          have hs_odd : Odd s.card := by
            have hsc : s.card = 2 ^ N - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ,
                  Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            rw [hsc]
            have hpow_even : Even (2 ^ N) := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN_pos
              rw [pow_succ']; exact ⟨2 ^ m, by ring⟩
            rcases hpow_even with ⟨m, hm⟩
            have hm_pos : 1 ≤ m := by have : 2 ≤ 2 ^ N := Nat.le_self_pow hN0 2; omega
            refine ⟨m - 1, ?_⟩; omega
          have hs_pm : ∀ x ∈ s, f x = 1 ∨ f x = -1 := fun x hx =>
            (abs_eq (by norm_num)).mp (le_antisymm (hbdd x) (hno x (Finset.mem_erase.mp hx).1))
          have hsum_ge : 1 ≤ |∑ x ∈ s, f x| := sum_pm_one_ne_zero hs_odd hs_pm
          have hsum_eq : ∑ x ∈ s, f x = -f x₁ := by
            have := Finset.add_sum_erase Finset.univ f (Finset.mem_univ x₁)
            have hbal' : ∑ x, f x = 0 := hbal; linarith
          rw [hsum_eq, abs_neg] at hsum_ge; linarith
        obtain ⟨x₂, hx₂_ne, hx₂⟩ := hex₂
        let t_p := min (1 - f x₁) (1 + f x₂)
        let t_m := min (1 + f x₁) (1 - f x₂)
        have htp_pos : 0 < t_p := lt_min (by linarith [(abs_lt.mp hx₁).2]) (by linarith [(abs_lt.mp hx₂).1])
        have htm_pos : 0 < t_m := lt_min (by linarith [(abs_lt.mp hx₁).1]) (by linarith [(abs_lt.mp hx₂).2])
        let d : (Fin N → Bool) → ℝ := fun x => if x = x₁ then 1 else if x = x₂ then -1 else 0
        let g_p : (Fin N → Bool) → ℝ := fun x => f x + t_p * d x
        let g_m : (Fin N → Bool) → ℝ := fun x => f x - t_m * d x
        have hd_sum : ∑ x, d x = 0 := by
          have h1 : ∑ x, d x = d x₁ + ∑ x ∈ Finset.univ.erase x₁, d x :=
            (Finset.add_sum_erase Finset.univ d (Finset.mem_univ x₁)).symm
          have h2 : ∑ x ∈ Finset.univ.erase x₁, d x = d x₂ := by
            rw [Finset.sum_eq_single_of_mem x₂ (Finset.mem_erase.mpr ⟨hx₂_ne, Finset.mem_univ x₂⟩)]
            intro x hx hxx₂; simp [d, (Finset.mem_erase.mp hx).1, hxx₂]
          have hd1 : d x₁ = 1 := by simp [d]
          have hd2 : d x₂ = -1 := by simp [d, hx₂_ne]
          linarith
        have hgp_bal : IsBalanced g_p := by
          unfold IsBalanced; simp only [g_p, Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, mul_zero, add_zero]; exact hbal
        have hgm_bal : IsBalanced g_m := by
          unfold IsBalanced; simp only [g_m, Finset.sum_sub_distrib, ← Finset.mul_sum, hd_sum, mul_zero, sub_zero]; exact hbal
        have hgp_bdd : IsBounded g_p := by
          intro x
          by_cases h1 : x = x₁
          · subst h1; have := min_le_left (1 - f x) (1 + f x₂); have := htp_pos.le
            have hx1b := abs_le.mp (hbdd x); rw [abs_le]; simp only [g_p, d, ↓reduceIte, mul_one]
            exact ⟨by linarith, by linarith⟩
          · by_cases h2 : x = x₂
            · subst h2; have := min_le_right (1 - f x₁) (1 + f x); have := htp_pos.le
              have hx2b := abs_le.mp (hbdd x); rw [abs_le]; simp only [g_p, d, h1, ↓reduceIte, mul_neg, mul_one]
              exact ⟨by linarith, by linarith⟩
            · simp only [g_p, d, h1, h2, ↓reduceIte, mul_zero, add_zero]; exact hbdd x
        have hgm_bdd : IsBounded g_m := by
          intro x
          by_cases h1 : x = x₁
          · subst h1; have := min_le_left (1 + f x) (1 - f x₂); have := htm_pos.le
            have hx1b := abs_le.mp (hbdd x); rw [abs_le]; simp only [g_m, d, ↓reduceIte, mul_one]
            exact ⟨by linarith, by linarith⟩
          · by_cases h2 : x = x₂
            · subst h2; have := min_le_right (1 + f x₁) (1 - f x); have := htm_pos.le
              have hx2b := abs_le.mp (hbdd x); rw [abs_le]; simp only [g_m, d, h1, ↓reduceIte, mul_neg, mul_one]
              exact ⟨by linarith, by linarith⟩
            · simp only [g_m, d, h1, h2, ↓reduceIte, mul_zero, sub_zero]; exact hbdd x
        let α := t_m / (t_p + t_m)
        let β := t_p / (t_p + t_m)
        have hsum_pos : 0 < t_p + t_m := add_pos htp_pos htm_pos
        have hα : 0 < α := div_pos htm_pos hsum_pos
        have hβ : 0 < β := div_pos htp_pos hsum_pos
        have hαβ : α + β = 1 := by dsimp [α, β]; have hne : t_p + t_m ≠ 0 := hsum_pos.ne'; field_simp; ring
        have hg_comb : f = fun x => α * g_p x + β * g_m x := by
          ext x; dsimp [α, β, g_p, g_m]; have hne : t_p + t_m ≠ 0 := hsum_pos.ne'; field_simp; ring
        have hgp_ne_gm : g_p ≠ g_m := by
          intro h; have hx1_eq := congr_fun h x₁
          simp only [g_p, g_m, d, ↓reduceIte, mul_one] at hx1_eq; linarith
        have hρ_ne : ρ ≠ 0 := abs_pos.mp hρ_pos
        have hnop_ne : noiseOp ρ g_p ≠ noiseOp ρ g_m :=
          fun h => hgp_ne_gm (noiseOp_injective hρ_ne h)
        have hx0 : ∃ x₀, noiseOp ρ g_p x₀ ≠ noiseOp ρ g_m x₀ := by
          by_contra h; push_neg at h; exact hnop_ne (funext h)
        obtain ⟨x₀, hx₀⟩ := hx0
        have hop : ∀ x, noiseOp ρ f x = α * noiseOp ρ g_p x + β * noiseOp ρ g_m x := by
          intro x; conv_lhs => rw [hg_comb]
          simp only [noiseOp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun y _ => by ring
        have hsum_lt : ∑ x, F9 (noiseOp ρ f x) <
            ∑ x, (α * F9 (noiseOp ρ g_p x) + β * F9 (noiseOp ρ g_m x)) := by
          refine Finset.sum_lt_sum ?_ ⟨x₀, Finset.mem_univ x₀, ?_⟩
          · intro x _; rw [hop x]; exact F9_convex_ineq hα.le hβ.le hαβ
          · rw [hop x₀]; exact F9_strict_convex_ineq hα hβ hαβ hx₀
        have hexp_lt : expect (fun x => F9 (noiseOp ρ f x)) <
            α * expect (fun x => F9 (noiseOp ρ g_p x)) +
            β * expect (fun x => F9 (noiseOp ρ g_m x)) := by
          unfold expect
          have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
          rw [div_lt_iff₀ h2N]
          have hsum_eq : ∑ x, (α * F9 (noiseOp ρ g_p x) + β * F9 (noiseOp ρ g_m x)) =
              (α * ((∑ x, F9 (noiseOp ρ g_p x)) / 2 ^ N) +
               β * ((∑ x, F9 (noiseOp ρ g_m x)) / 2 ^ N)) * 2 ^ N := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; field_simp
          linarith
        have hgp_le := hbdd_weak N g_p ρ hgp_bal hgp_bdd hρ_lt.le
        have hgm_le := hbdd_weak N g_m ρ hgm_bal hgm_bdd hρ_lt.le
        have hcomb_le : α * expect (fun x => F9 (noiseOp ρ g_p x)) +
            β * expect (fun x => F9 (noiseOp ρ g_m x)) ≤ F9 |ρ| := by
          calc α * expect (fun x => F9 (noiseOp ρ g_p x)) +
               β * expect (fun x => F9 (noiseOp ρ g_m x))
              ≤ α * F9 |ρ| + β * F9 |ρ| :=
                add_le_add (mul_le_mul_of_nonneg_left hgp_le hα.le)
                  (mul_le_mul_of_nonneg_left hgm_le hβ.le)
            _ = F9 |ρ| := by rw [← add_mul, hαβ, one_mul]
        linarith
  · intro hdict
    exact dictator_F9_value ρ hdict
