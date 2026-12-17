-- Prove2me | solution 1 for OracleDistill.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:56:52.395555+00:00
-- url     : https://prove2.me/submissions/7fb12276-f2d9-4f79-b8a5-ae0d54e6a853

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace A8L12

variable {n m L : ℕ}

/-- The factor of block `l` of a branch vector. -/
noncomputable def blk (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (τl : Bits m)
    (b : Bool) : Bits n × Bits m → ℂ :=
  if b then beta1 Θs f x τl else beta0 Θs f x τl

lemma branchVec_eq (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (y : Bits m)
    (τ : Fin L → Bits m) (h : Fin L → Bool) (F : Full n m L) :
    branchVec Θs f x y τ h F = if F.1.2 = x ∧ F.2.2 = y then
      ∏ l, blk Θs f x (τ l) (h l) (F.1.1 l, F.2.1 l) else 0 := by
  unfold branchVec blk
  rfl

/-- A sum over the stage 2 space of a function supported on the data value `(x, y)` and of
product form over the blocks factorizes. -/
lemma sum_factor {R : Type*} [CommSemiring R] (x : Bits n) (y : Bits m)
    (g : Fin L → Bits n × Bits m → R) :
    (∑ F : Full n m L, if F.1.2 = x ∧ F.2.2 = y then ∏ l, g l (F.1.1 l, F.2.1 l) else 0) =
      ∏ l, ∑ zw : Bits n × Bits m, g l zw := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single x]
  · trans ∑ qi : QI n L, ∏ l, ∑ w : Bits m, g l (qi l, w)
    · apply Finset.sum_congr rfl
      intro qi _
      rw [Fintype.prod_sum (fun (l : Fin L) (w : Bits m) => g l (qi l, w))]
      apply Finset.sum_congr rfl
      intro qr _
      rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    · rw [← Fintype.prod_sum (fun (l : Fin L) (z : Bits n) => ∑ w : Bits m, g l (z, w))]
      try (apply Finset.prod_congr rfl; intro l _; rw [Fintype.sum_prod_type])
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro qi _
    apply Finset.sum_eq_zero
    intro qr _
    apply Finset.sum_eq_zero
    intro dr _
    simp [hb]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

lemma beta1_ne {Θs : Bits n → ℂ} {f : Bits n → Bits m} {x : Bits n} {τl : Bits m}
    {zw : Bits n × Bits m} (h : beta1 Θs f x τl zw ≠ 0) : zw.1 = x := by
  by_contra hz
  apply h
  simp [beta1, hz]

lemma beta0_x (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (τl : Bits m)
    (w : Bits m) : beta0 Θs f x τl (x, w) = 0 := by
  simp [beta0]

lemma norm_sgn {k : ℕ} (a z : Bits k) : ‖sgn a z‖ = 1 := by
  simp [sgn]

lemma norm_plus_sq (k : ℕ) (w : Bits k) : ‖plusState k w‖ ^ 2 = (1 / 2 : ℝ) ^ k := by
  simp only [plusState, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow, ← pow_mul]
  rw [mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma sum_plus (k : ℕ) : ∑ _w : Bits k, (1 / 2 : ℝ) ^ k = 1 := by
  rw [Finset.sum_const, Finset.card_univ]
  simp [Fintype.card_fun, Fintype.card_bool]

lemma xorB_xorB (y x : Bits n) : xorB (xorB y x) x = y := by
  funext i
  unfold xorB
  cases y i <;> cases x i <;> rfl

/-- Translation by `x` on bitstrings. -/
def xorEquiv (x : Bits n) : Bits n ≃ Bits n where
  toFun z := xorB z x
  invFun z := xorB z x
  left_inv z := xorB_xorB z x
  right_inv z := xorB_xorB z x

lemma xorB_self (x : Bits n) : xorB x x = zeroB n := by
  funext i
  unfold xorB zeroB
  cases x i <;> rfl

lemma norm_beta1 (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (τl : Bits m) :
    ∑ zw : Bits n × Bits m, ‖beta1 Θs f x τl zw‖ ^ 2 = matchedPower Θs := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [beta1, if_true, norm_mul, mul_pow, norm_sgn, one_pow, mul_one, norm_plus_sq]
    rw [← Finset.mul_sum, sum_plus, mul_one]
    rfl
  · intro z _ hz
    simp [beta1, hz]
  · intro h
    exact absurd (Finset.mem_univ x) h

lemma norm_beta0 (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (f : Bits n → Bits m) (x : Bits n)
    (τl : Bits m) :
    ∑ zw : Bits n × Bits m, ‖beta0 Θs f x τl zw‖ ^ 2 = 1 - matchedPower Θs := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ z : Bits n, ∑ w : Bits m, ‖beta0 Θs f x τl (z, w)‖ ^ 2 =
      if z = x then 0 else ‖Θs (xorB z x)‖ ^ 2 := by
    intro z
    by_cases hz : z = x
    · simp [beta0, hz]
    · simp only [beta0, hz, if_false, norm_mul, mul_pow, norm_sgn, one_pow, one_mul,
        norm_plus_sq, queryState]
      rw [← Finset.mul_sum, sum_plus, mul_one]
  simp_rw [h1]
  have h2 : ∑ z : Bits n, ‖Θs (xorB z x)‖ ^ 2 = 1 := by
    rw [← hΘ]
    exact Equiv.sum_comp (xorEquiv x) (fun y => ‖Θs y‖ ^ 2)
  have h3 : ∀ z, (if z = x then (0 : ℝ) else ‖Θs (xorB z x)‖ ^ 2) =
      ‖Θs (xorB z x)‖ ^ 2 - (if z = x then ‖Θs (xorB z x)‖ ^ 2 else 0) := by
    intro z
    split_ifs <;> simp
  simp_rw [h3]
  rw [Finset.sum_sub_distrib, h2, Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ x),
    xorB_self]
  rfl


lemma sgn_prod {k : ℕ} (a z : Bits k) :
    sgn a z = ∏ i, (if (a i && z i) = true then (-1 : ℂ) else 1) := by
  unfold sgn dotB
  rw [← Finset.prod_const, Finset.prod_filter]

lemma sgn_flip {k : ℕ} (c w : Bits k) (j : Fin k) :
    sgn c (Function.update w j (!w j)) = (if c j = true then -1 else 1) * sgn c w := by
  rw [sgn_prod, sgn_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => if (c i && w i) = true then (-1 : ℂ) else 1)
      (Finset.mem_univ j)]
  have hrest : ∏ i ∈ Finset.univ.erase j,
      (if (c i && Function.update w j (!w j) i) = true then (-1 : ℂ) else 1) =
      ∏ i ∈ Finset.univ.erase j, (if (c i && w i) = true then (-1 : ℂ) else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self]
  cases c j <;> cases w j <;> simp

lemma branch_orth (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (y : Bits m)
    (τ : Fin L → Bits m) (h h' : Fin L → Bool) (hne : h ≠ h') :
    ip (branchVec Θs f x y τ h) (branchVec Θs f x y τ h') = 0 := by
  have hip : ip (branchVec Θs f x y τ h) (branchVec Θs f x y τ h') =
      ∏ l, ∑ zw, star (blk Θs f x (τ l) (h l) zw) * blk Θs f x (τ l) (h' l) zw := by
    rw [← sum_factor x y]
    unfold ip
    apply Finset.sum_congr rfl
    intro F _
    rw [branchVec_eq, branchVec_eq]
    split_ifs <;> simp [star_prod, Finset.prod_mul_distrib]
  rw [hip]
  obtain ⟨l, hl⟩ : ∃ l, h l ≠ h' l := by
    by_contra hc
    push_neg at hc
    exact hne (funext hc)
  apply Finset.prod_eq_zero (Finset.mem_univ l)
  apply Finset.sum_eq_zero
  intro zw _
  obtain ⟨z, w⟩ := zw
  by_cases hz : z = x
  · subst hz
    cases h1 : h l <;> cases h2 : h' l <;> simp_all [blk, beta0_x]
  · have hb1 : beta1 Θs f x (τ l) (z, w) = 0 := by
      by_contra hb
      exact hz (beta1_ne hb)
    cases h1 : h l <;> cases h2 : h' l <;> simp_all [blk]


lemma branch_norm (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (f : Bits n → Bits m) (x : Bits n)
    (y : Bits m) (τ : Fin L → Bits m) (h : Fin L → Bool) :
    ∑ F, ‖branchVec Θs f x y τ h F‖ ^ 2 =
      matchedPower Θs ^ weight h * (1 - matchedPower Θs) ^ (L - weight h) := by
  have hn : ∑ F, ‖branchVec Θs f x y τ h F‖ ^ 2 =
      ∏ l, ∑ zw, ‖blk Θs f x (τ l) (h l) zw‖ ^ 2 := by
    rw [← sum_factor x y]
    apply Finset.sum_congr rfl
    intro F _
    rw [branchVec_eq]
    split_ifs <;> simp [norm_prod, Finset.prod_pow]
  rw [hn]
  have hb : ∀ l, ∑ zw, ‖blk Θs f x (τ l) (h l) zw‖ ^ 2 =
      if h l = true then matchedPower Θs else 1 - matchedPower Θs := by
    intro l
    cases hl : h l
    · simp only [blk, if_false, Bool.false_eq_true]
      exact norm_beta0 Θs hΘ f x (τ l)
    · simp only [blk, if_true]
      exact norm_beta1 Θs f x (τ l)
  simp_rw [hb]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun l : Fin L => h l = true)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hw : weight h = (Finset.univ.filter fun l : Fin L => h l = true).card := rfl
  congr 2
  omega


lemma sgn_xorL {k : ℕ} (a b w : Bits k) : sgn (xorB a b) w = sgn a w * sgn b w := by
  rw [sgn_prod, sgn_prod, sgn_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorB
  cases a i <;> cases b i <;> cases w i <;> simp

lemma sgn_comm {k : ℕ} (a w : Bits k) : sgn a w = sgn w a := by
  rw [sgn_prod, sgn_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Bool.and_comm]

lemma sgn_sq {k : ℕ} (a x : Bits k) : sgn a x * sgn a x = 1 := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  simp

lemma xorB_eq_zero {k : ℕ} (u c : Bits k) : xorB u c = zeroB k ↔ u = c := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    unfold xorB zeroB at this
    cases hu : u i <;> cases hc : c i <;> simp_all
  · rintro rfl
    exact xorB_self u

lemma sum_sgn {k : ℕ} (a : Bits k) :
    ∑ w : Bits k, sgn a w = if a = zeroB k then (2 : ℂ) ^ k else 0 := by
  simp_rw [sgn_prod]
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
    if (a i && b) = true then (-1 : ℂ) else 1)]
  have hf : ∀ i, (∑ b : Bool, if (a i && b) = true then (-1 : ℂ) else 1) =
      if a i = true then 0 else 2 := by
    intro i
    cases a i <;> simp [Fintype.sum_bool] <;> norm_num
  simp_rw [hf]
  by_cases ha : a = zeroB k
  · subst ha
    simp [zeroB]
  · rw [if_neg ha]
    obtain ⟨i, hi⟩ : ∃ i, a i = true := by
      by_contra hc
      push_neg at hc
      apply ha
      funext i
      simpa [zeroB] using hc i
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma had_plus {k : ℕ} (u c : Bits k) :
    ∑ w, hadamardN k u w * (sgn c w * plusState k w) = if u = c then 1 else 0 := by
  simp only [hadamardN, plusState]
  have h1 : ∀ w : Bits k, sgn u w / ((Real.sqrt 2 : ℂ)) ^ k *
      (sgn c w * (1 / ((Real.sqrt 2 : ℂ)) ^ k)) = sgn (xorB u c) w / 2 ^ k := by
    intro w
    rw [sgn_xorL, ← sqrt2_sq, ← pow_mul, mul_comm 2 k, pow_mul]
    have : ((Real.sqrt 2 : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by
      rw [Complex.ofReal_ne_zero]; positivity)
    field_simp
  simp_rw [h1]
  rw [← Finset.sum_div, sum_sgn]
  by_cases huc : u = c
  · rw [if_pos ((xorB_eq_zero u c).mpr huc), if_pos huc]
    field_simp
  · rw [if_neg (fun h => huc ((xorB_eq_zero u c).mp h)), if_neg huc, zero_div]

lemma had_sq {k : ℕ} (u u' : Bits k) :
    ∑ w, hadamardN k u w * hadamardN k w u' = if u = u' then 1 else 0 := by
  rw [← had_plus u u']
  apply Finset.sum_congr rfl
  intro w _
  simp only [hadamardN, plusState]
  rw [sgn_comm w u']
  ring

lemma hadQR_sq : (hadQR : Matrix (Full n m L) (Full n m L) ℂ) * hadQR = 1 := by
  ext F F''
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single F.1]
  · simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single F.2.2]
    · simp only [hadQR, Matrix.of_apply, true_and]
      by_cases hc : F.1 = F''.1 ∧ F.2.2 = F''.2.2
      · simp only [hc, and_self, if_true]
        have hprod : ∑ qr : QR m L, (∏ l, hadamardN m (F.2.1 l) (qr l)) *
            ∏ l, hadamardN m (qr l) (F''.2.1 l) = ∏ l, (if F.2.1 l = F''.2.1 l then 1 else 0) := by
          simp_rw [← Finset.prod_mul_distrib]
          rw [← Fintype.prod_sum (fun (l : Fin L) (w : Bits m) =>
            hadamardN m (F.2.1 l) w * hadamardN m w (F''.2.1 l))]
          simp_rw [had_sq]
        rw [hprod, Finset.prod_boole, Matrix.one_apply]
        by_cases hq : F.2.1 = F''.2.1
        · have hF : F = F'' := Prod.ext hc.1 (Prod.ext hq hc.2)
          simp [hF]
        · have hF : F ≠ F'' := fun h => hq (by rw [h])
          have : ¬ ∀ l, F.2.1 l = F''.2.1 l := fun h => hq (funext h)
          simp [hF, this]
      · have hF : F ≠ F'' := fun h => hc ⟨by rw [h], by rw [h]⟩
        rw [Matrix.one_apply, if_neg hF]
        apply Finset.sum_eq_zero
        intro qr _
        by_cases h1 : F.1 = F''.1
        · have h2 : F.2.2 ≠ F''.2.2 := fun h2 => hc ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro qr _
      simp [hadQR, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro p _
    simp [hadQR, Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h


/-- The block factors after the Hadamard transform of the response registers. -/
noncomputable def gblk (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (τl : Bits m)
    (b : Bool) : Bits n × Bits m → ℂ :=
  if b then (fun zu => if zu.1 = x ∧ zu.2 = xorB (f x) τl then Θs (zeroB n) else 0)
  else (fun zu => if zu.1 ≠ x ∧ zu.2 = xorB τl (f zu.1) then Θs (xorB zu.1 x) else 0)

lemma had_blk (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (τl : Bits m) (b : Bool)
    (z : Bits n) (u : Bits m) :
    ∑ w, hadamardN m u w * blk Θs f x τl b (z, w) = gblk Θs f x τl b (z, u) := by
  cases b
  · simp only [blk, gblk, Bool.false_eq_true, if_false, beta0]
    have h1 : ∀ w, hadamardN m u w * (sgn τl w * sgn (f z) w *
        (if z = x then 0 else queryState Θs x z) * plusState m w) =
        (if z = x then 0 else queryState Θs x z) *
          (hadamardN m u w * (sgn (xorB τl (f z)) w * plusState m w)) := by
      intro w
      rw [sgn_xorL]
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum, had_plus]
    by_cases hz : z = x
    · simp [hz]
    · by_cases hu : u = xorB τl (f z)
      · simp [hz, hu, queryState]
      · simp [hz, hu]
  · simp only [blk, gblk, if_true, beta1]
    have h1 : ∀ w, hadamardN m u w * ((if z = x then Θs (zeroB n) else 0) *
        sgn (xorB (f x) τl) w * plusState m w) =
        (if z = x then Θs (zeroB n) else 0) *
          (hadamardN m u w * (sgn (xorB (f x) τl) w * plusState m w)) := by
      intro w
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum, had_plus]
    by_cases hz : z = x <;> by_cases hu : u = xorB (f x) τl <;> simp [hz, hu]

/-- The Hadamard-rotated branch vector. -/
noncomputable def gvec (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (y : Bits m)
    (τ : Fin L → Bits m) (h : Fin L → Bool) : Full n m L → ℂ :=
  fun F => if F.1.2 = x ∧ F.2.2 = y then ∏ l, gblk Θs f x (τ l) (h l) (F.1.1 l, F.2.1 l) else 0

lemma hadQR_branch (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (y : Bits m)
    (τ : Fin L → Bits m) (h : Fin L → Bool) :
    hadQR *ᵥ branchVec Θs f x y τ h = gvec Θs f x y τ h := by
  funext F
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single F.1]
  · simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single F.2.2]
    · simp only [hadQR, Matrix.of_apply, true_and, and_self, if_true, branchVec_eq, gvec]
      split_ifs with hc
      · simp_rw [← Finset.prod_mul_distrib]
        rw [← Fintype.prod_sum (fun (l : Fin L) (w : Bits m) =>
          hadamardN m (F.2.1 l) w * blk Θs f x (τ l) (h l) (F.1.1 l, w))]
        simp_rw [had_blk]
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro qr _
      simp [hadQR, Ne.symm hb]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro p _
    simp [hadQR, Ne.symm hb]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

lemma aggDiag_gvec (w : ℝ) (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (y : Bits m)
    (τ : Fin L → Bits m) (h : Fin L → Bool) :
    (aggDiag w : Matrix (Full n m L) (Full n m L) ℂ) *ᵥ gvec Θs f x y τ h =
      sgn (respVec w f x τ h) y • gvec Θs f x y τ h := by
  funext F
  rw [aggDiag, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hG : gvec Θs f x y τ h F = 0
  · rw [hG, mul_zero, mul_zero]
  · congr 1
    have hc : F.1.2 = x ∧ F.2.2 = y := by
      by_contra hc
      apply hG
      simp only [gvec, if_neg hc]
    have hG' := hG
    simp only [gvec, if_pos hc] at hG'
    have hl : ∀ l, gblk Θs f x (τ l) (h l) (F.1.1 l, F.2.1 l) ≠ 0 := fun l h0 =>
      hG' (Finset.prod_eq_zero (Finset.mem_univ l) h0)
    have hsupp : ∀ l, (h l = true → F.1.1 l = x ∧ F.2.1 l = xorB (f x) (τ l)) ∧
        (h l = false → F.1.1 l ≠ x) := by
      intro l
      have h1 := hl l
      cases hb : h l
      · simp only [hb] at h1
        refine ⟨fun h0 => absurd h0 (by simp), fun _ => ?_⟩
        intro hzx
        apply h1
        simp [gblk, hzx]
      · simp only [hb] at h1
        refine ⟨fun _ => ?_, fun h0 => absurd h0 (by simp)⟩
        by_contra hn
        apply h1
        simp only [gblk, if_true]
        rw [if_neg hn]
    have hcount : ∀ j, respCount F j = branchCount f x τ h j := by
      intro j
      unfold respCount branchCount
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hc.1]
      cases hb : h l
      · simp [(hsupp l).2 hb]
      · obtain ⟨h1, h2⟩ := (hsupp l).1 hb
        simp [h1, h2, xorB, Bool.xor_comm]
    unfold sgn dotB respVec
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcount, hc.2, Bool.and_eq_true,
      decide_eq_true_eq]

lemma aggU_branch (w : ℝ) (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (y : Bits m)
    (τ : Fin L → Bits m) (h : Fin L → Bool) :
    aggU w *ᵥ branchVec Θs f x y τ h = sgn (respVec w f x τ h) y • branchVec Θs f x y τ h := by
  unfold aggU
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hadQR_branch, aggDiag_gvec,
    Matrix.mulVec_smul, ← hadQR_branch, Matrix.mulVec_mulVec, hadQR_sq, Matrix.one_mulVec]

lemma aggInput_eq (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (y : Bits m)
    (τ : Fin L → Bits m) :
    aggInput Θs f x y τ = ∑ h : Fin L → Bool, branchVec Θs f x y τ h := by
  funext F
  rw [Finset.sum_apply]
  simp only [aggInput, branchVec_eq]
  split_ifs with hc
  · rw [← Fintype.prod_sum (fun (l : Fin L) (b : Bool) => blk Θs f x (τ l) b (F.1.1 l, F.2.1 l)),
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro l _
    rw [Fintype.sum_bool]
    simp only [blk, if_true, Bool.false_eq_true, if_false, beta1, beta0, postQuery, queryState]
    by_cases hz : F.1.1 l = x
    · rw [hz, if_pos rfl, if_pos rfl, xorB_self, sgn_xorL]
      have : (-1 : ℂ) ^ dotB (τ l) (F.2.1 l) = sgn (τ l) (F.2.1 l) := rfl
      rw [this]
      ring
    · rw [if_neg hz, if_neg hz]
      have : (-1 : ℂ) ^ dotB (τ l) (F.2.1 l) = sgn (τ l) (F.2.1 l) := rfl
      rw [this]
      ring
  · simp

lemma pythag {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (a : κ → ℂ) (B : κ → ι → ℂ)
    (horth : ∀ h h', h ≠ h' → ip (B h) (B h') = 0) :
    ∑ F, ‖∑ h, a h * B h F‖ ^ 2 = ∑ h, ‖a h‖ ^ 2 * ∑ F, ‖B h F‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul',
    ← Complex.star_def]
  have h1 : ∀ F, star (∑ h, a h * B h F) * (∑ h, a h * B h F) =
      ∑ h, ∑ h', star (a h * B h F) * (a h' * B h' F) := by
    intro F
    rw [star_sum, Finset.sum_mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_comm, Finset.sum_eq_single h]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F _
    rw [star_mul']
    ring
  · intro h' _ hne
    have hip := horth h h' (Ne.symm hne)
    unfold ip at hip
    calc ∑ F, star (a h * B h F) * (a h' * B h' F)
        = star (a h) * a h' * ∑ F, star (B h F) * B h' F := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro F _
          rw [star_mul']
          ring
      _ = 0 := by rw [hip, mul_zero]
  · intro h0
    exact absurd (Finset.mem_univ h) h0

end A8L12

open A8L12 in
/-- **Lemma 12** (Aggregation error; arXiv:2609.31596v1, Lemma 12, p. 40). For a unit seed and any
threshold `w*`, the response aggregation error is at most `2 √Pr[v(H) ≠ f(x)]`, where the hit
pattern `H` has i.i.d. Bernoulli(`η`) entries, `η = |⟨0^n|Θ_s⟩|²`. -/
theorem solution {n m L : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (w : ℝ) (f : Bits n → Bits m)
    (x : Bits n) (y : Bits m) (τ : Fin L → Bits m) :
    epsAgg Θs L w f x y τ ≤ 2 * Real.sqrt (mismatchProb (matchedPower Θs) w f x τ) := by
  have hvec : (fun F => (aggU w *ᵥ aggInput Θs f x y τ) F - sgn (f x) y * aggInput Θs f x y τ F) =
      fun F => ∑ h : Fin L → Bool,
        (sgn (respVec w f x τ h) y - sgn (f x) y) * branchVec Θs f x y τ h F := by
    funext F
    rw [aggInput_eq, Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    rw [aggU_branch, Pi.smul_apply, smul_eq_mul]
    ring
  unfold epsAgg
  rw [hvec]
  unfold vnorm
  rw [pythag _ _ (fun h h' hne => branch_orth Θs f x y τ h h' hne)]
  simp_rw [branch_norm Θs hΘ f x y τ]
  have hη0 : 0 ≤ matchedPower Θs := by unfold matchedPower; positivity
  have hη1 : matchedPower Θs ≤ 1 := by
    unfold matchedPower
    rw [← hΘ]
    exact Finset.single_le_sum (f := fun z => ‖Θs z‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ _)
  have hbound : ∑ h : Fin L → Bool, ‖sgn (respVec w f x τ h) y - sgn (f x) y‖ ^ 2 *
      (matchedPower Θs ^ weight h * (1 - matchedPower Θs) ^ (L - weight h)) ≤
      4 * mismatchProb (matchedPower Θs) w f x τ := by
    unfold mismatchProb hitProb
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    have hp : 0 ≤ matchedPower Θs ^ weight h * (1 - matchedPower Θs) ^ (L - weight h) :=
      mul_nonneg (pow_nonneg hη0 _) (pow_nonneg (by linarith) _)
    by_cases hv : respVec w f x τ h = f x
    · rw [if_neg (not_not.mpr hv), hv, sub_self, norm_zero]
      simp
    · rw [if_pos hv]
      have h2 : ‖sgn (respVec w f x τ h) y - sgn (f x) y‖ ≤ 2 := by
        calc _ ≤ ‖sgn (respVec w f x τ h) y‖ + ‖sgn (f x) y‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_sgn, norm_sgn]; norm_num
      have h0 : 0 ≤ ‖sgn (respVec w f x τ h) y - sgn (f x) y‖ := norm_nonneg _
      have h4 : ‖sgn (respVec w f x τ h) y - sgn (f x) y‖ ^ 2 ≤ 4 := by nlinarith
      nlinarith
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine (Real.sqrt_le_sqrt hbound).trans ?_
  rw [Real.sqrt_mul (by norm_num), hsqrt4]
