-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:40:20.57787+00:00
-- url     : https://prove2.me/submissions/ed1ed9b3-9ea0-43cf-b01e-aafb81122e58

import Theorems.hex_3a.hex_fd.Thm_QuantumSepPoly_Frobenius_lemma_4_4
import Theorems.hex_8b.hex_17.Thm_QuantumSepPoly_Frobenius_lemma_5_5

open QuantumSepPoly.Frobenius
open scoped ComplexOrder

namespace L56

variable {d : ℕ}

/-- Squared Frobenius norm. -/
noncomputable def fsq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : ℝ := ∑ a, ∑ b, ‖M a b‖ ^ 2

lemma fsq_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : 0 ≤ fsq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frob_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : frob M = Real.sqrt (fsq M) := rfl

lemma frob_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : 0 ≤ frob M := Real.sqrt_nonneg _

lemma frob_sq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : frob M ^ 2 = fsq M :=
  Real.sq_sqrt (fsq_nonneg M)

lemma frob_le_of_fsq_le {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι ι ℂ} {N : Matrix κ κ ℂ}
    (h : fsq M ≤ fsq N) : frob M ≤ frob N := Real.sqrt_le_sqrt h

/-- The inner form `⟨t, Y t⟩`. -/
def form {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℂ) (t : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, star (t i) * Y i j * t j

lemma pv_eq (Y : Bip d) (x y : Vec d) : productValue Y x y = (form Y (tensorVec x y)).re := rfl

lemma form_add {ι : Type*} [Fintype ι] (Y Z : Matrix ι ι ℂ) (t : ι → ℂ) :
    form (Y + Z) t = form Y t + form Z t := by
  simp only [form, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma form_sub {ι : Type*} [Fintype ι] (Y Z : Matrix ι ι ℂ) (t : ι → ℂ) :
    form (Y - Z) t = form Y t - form Z t := by
  simp only [form, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma form_smul {ι : Type*} [Fintype ι] (c : ℂ) (Y : Matrix ι ι ℂ) (t : ι → ℂ) :
    form (c • Y) t = c * form Y t := by
  simp only [form, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma sq_tensor (x y : Vec d) : ∑ i, ‖tensorVec x y i‖ ^ 2 = vecSq x * vecSq y := by
  simp only [tensorVec, vecSq, norm_mul, mul_pow, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Cauchy–Schwarz: `|⟨t, Y t⟩| ≤ ‖Y‖_F` for a unit vector `t`. -/
lemma norm_form_le {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℂ) (t : ι → ℂ)
    (ht : ∑ i, ‖t i‖ ^ 2 = 1) : ‖form Y t‖ ≤ frob Y := by
  have h1 : ‖form Y t‖ ≤ ∑ i, ∑ j, ‖Y i j‖ * (‖t i‖ * ‖t j‖) := by
    unfold form
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, norm_star]; apply le_of_eq; ring
  have h2 : (∑ i, ∑ j, ‖Y i j‖ * (‖t i‖ * ‖t j‖)) ^ 2 ≤
      (∑ i, ∑ j, ‖Y i j‖ ^ 2) * (∑ i, ∑ j, (‖t i‖ * ‖t j‖) ^ 2) := by
    simp only [← Finset.sum_product']
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : (∑ i, ∑ j, (‖t i‖ * ‖t j‖) ^ 2) = 1 := by
    simp only [mul_pow, ← Finset.sum_mul_sum, ht, one_mul]
  rw [h3, mul_one] at h2
  have h4 : 0 ≤ ∑ i, ∑ j, ‖Y i j‖ * (‖t i‖ * ‖t j‖) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  calc ‖form Y t‖ ≤ ∑ i, ∑ j, ‖Y i j‖ * (‖t i‖ * ‖t j‖) := h1
    _ ≤ frob Y := by
        rw [frob_eq]; apply Real.le_sqrt_of_sq_le; exact h2

lemma abs_pv_le (Y : Bip d) (x y : Vec d) (hx : vecSq x = 1) (hy : vecSq y = 1) :
    |productValue Y x y| ≤ frob Y := by
  rw [pv_eq]
  refine (Complex.abs_re_le_norm _).trans (norm_form_le Y _ ?_)
  rw [sq_tensor, hx, hy, one_mul]

end L56

namespace L56

variable {d : ℕ}

lemma trace1_add (X Y : Bip d) : trace1 (X + Y) = trace1 X + trace1 Y := by
  ext a b; simp [trace1, Finset.sum_add_distrib]
lemma trace1_sub (X Y : Bip d) : trace1 (X - Y) = trace1 X - trace1 Y := by
  ext a b; simp [trace1, Finset.sum_sub_distrib]
lemma trace1_smul (c : ℂ) (X : Bip d) : trace1 (c • X) = c • trace1 X := by
  ext a b; simp [trace1, Finset.mul_sum]
lemma trace0_add (X Y : Bip d) : trace0 (X + Y) = trace0 X + trace0 Y := by
  ext a b; simp [trace0, Finset.sum_add_distrib]
lemma trace0_sub (X Y : Bip d) : trace0 (X - Y) = trace0 X - trace0 Y := by
  ext a b; simp [trace0, Finset.sum_sub_distrib]
lemma trace0_smul (c : ℂ) (X : Bip d) : trace0 (c • X) = c • trace0 X := by
  ext a b; simp [trace0, Finset.mul_sum]

lemma trace1_tA (A : Op d) : trace1 (tensorOp A 1) = (d : ℂ) • A := by
  ext a b; simp [trace1, tensorOp, Matrix.one_apply]
lemma trace1_tB (B : Op d) : trace1 (tensorOp 1 B) = B.trace • (1 : Op d) := by
  ext a b; simp [trace1, tensorOp, Matrix.one_apply, Matrix.trace, Finset.mul_sum]
lemma trace1_one : trace1 (1 : Bip d) = (d : ℂ) • (1 : Op d) := by
  ext a b; simp [trace1, Matrix.one_apply, Prod.ext_iff]
lemma trace0_tA (A : Op d) : trace0 (tensorOp A 1) = A.trace • (1 : Op d) := by
  ext a b; simp [trace0, tensorOp, Matrix.one_apply, Matrix.trace, Finset.sum_mul]
lemma trace0_tB (B : Op d) : trace0 (tensorOp 1 B) = (d : ℂ) • B := by
  ext a b; simp [trace0, tensorOp, Matrix.one_apply]
lemma trace0_one : trace0 (1 : Bip d) = (d : ℂ) • (1 : Op d) := by
  ext a b; simp [trace0, Matrix.one_apply, Prod.ext_iff]

lemma trace_trace1 (X : Bip d) : (trace1 X).trace = X.trace := by
  simp [trace1, Matrix.trace, Fintype.sum_prod_type]
lemma trace_trace0 (X : Bip d) : (trace0 X).trace = X.trace := by
  simp only [trace0, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma trace1_project (hd : 0 < d) (X : Bip d) : trace1 (project X) = 0 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold project alpha
  rw [trace1_add, trace1_sub, trace1_sub, trace1_smul, trace1_smul, trace1_smul, trace1_tA, trace1_tB,
    trace1_one, trace_trace0, smul_smul, smul_smul, smul_smul]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  field_simp
  try ring

lemma trace0_project (hd : 0 < d) (X : Bip d) : trace0 (project X) = 0 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold project alpha
  rw [trace0_add, trace0_sub, trace0_sub, trace0_smul, trace0_smul, trace0_smul, trace0_tA, trace0_tB,
    trace0_one, trace_trace1, smul_smul, smul_smul, smul_smul]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  field_simp
  try ring

/-- Frobenius inner product. -/
def ip {ι : Type*} [Fintype ι] (U W : Matrix ι ι ℂ) : ℂ := ∑ a, ∑ b, star (U a b) * W a b

lemma fsq_add {ι : Type*} [Fintype ι] (U W : Matrix ι ι ℂ) :
    fsq (U + W) = fsq U + fsq W + 2 * (ip U W).re := by
  simp only [fsq, ip, Matrix.add_apply, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  try ring

lemma ip_add {ι : Type*} [Fintype ι] (U W W' : Matrix ι ι ℂ) : ip U (W + W') = ip U W + ip U W' := by
  simp [ip, mul_add, Finset.sum_add_distrib]
lemma ip_sub {ι : Type*} [Fintype ι] (U W W' : Matrix ι ι ℂ) : ip U (W - W') = ip U W - ip U W' := by
  simp [ip, mul_sub, Finset.sum_sub_distrib]
lemma ip_smul {ι : Type*} [Fintype ι] (U W : Matrix ι ι ℂ) (c : ℂ) : ip U (c • W) = c * ip U W := by
  simp only [ip, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma ip_tA (P : Bip d) (A : Op d) : ip P (tensorOp A 1) = ∑ i, ∑ j, A i j * star (trace1 P i j) := by
  simp only [ip, tensorOp, trace1, star_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · rw [Matrix.one_apply_eq]; ring
  · intro e _ he; rw [Matrix.one_apply_ne (Ne.symm he)]; ring
  · simp

lemma ip_tB (P : Bip d) (B : Op d) : ip P (tensorOp 1 B) = ∑ c, ∑ e, B c e * star (trace0 P c e) := by
  simp only [ip, tensorOp, trace0, star_sum, Finset.mul_sum, Fintype.sum_prod_type]
  have h : ∀ i c, (∑ j, ∑ e, star (P (i, c) (j, e)) * ((1 : Op d) i j * B c e)) =
      ∑ e, B c e * star (P (i, c) (i, e)) := by
    intro i c
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun e _ => ?_; rw [Matrix.one_apply_eq]; ring
    · intro j _ hj; refine Finset.sum_eq_zero fun e _ => ?_
      rw [Matrix.one_apply_ne (Ne.symm hj)]; ring
    · simp
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

lemma ip_one (P : Bip d) : ip P 1 = star P.trace := by
  simp only [ip, Matrix.one_apply, Matrix.trace, Matrix.diag, star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma fsq_project_le (hd : 0 < d) (X : Bip d) : fsq (project X) ≤ fsq X := by
  have h0 : ip (project X) (X - project X) = 0 := by
    have e : X - project X = (1 / (d : ℂ)) • tensorOp (trace1 X) 1 + (1 / (d : ℂ)) • tensorOp 1 (trace0 X)
        - alpha X • 1 := by
      unfold project; abel
    rw [e, ip_sub, ip_add, ip_smul, ip_smul, ip_smul, ip_tA, ip_tB, ip_one, trace1_project hd,
      trace0_project hd]
    have htr : (project X).trace = 0 := by rw [← trace_trace1, trace1_project hd, Matrix.trace_zero]
    simp [htr]
  have := fsq_add (project X) (X - project X)
  rw [add_sub_cancel, h0, Complex.zero_re, mul_zero, add_zero] at this
  linarith [fsq_nonneg (X - project X)]

lemma frob_project_le (hd : 0 < d) (X : Bip d) : frob (project X) ≤ frob X :=
  frob_le_of_fsq_le (fsq_project_le hd X)

end L56

namespace L56

variable {d : ℕ}

lemma cn (z : ℂ) : ((‖z‖ : ℂ)) ^ 2 = star z * z := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl

lemma form_tA (A : Op d) (x y : Vec d) :
    form (tensorOp A 1) (tensorVec x y) = form A x * (vecSq y : ℂ) := by
  simp only [form, tensorOp, tensorVec, vecSq, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · rw [Matrix.one_apply_eq, cn, star_mul']; ring
  · intro e _ he; rw [Matrix.one_apply_ne (Ne.symm he)]; ring
  · simp

lemma form_tB (B : Op d) (x y : Vec d) :
    form (tensorOp 1 B) (tensorVec x y) = (vecSq x : ℂ) * form B y := by
  simp only [form, tensorOp, tensorVec, vecSq, Fintype.sum_prod_type]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.one_apply_eq, cn, star_mul']; ring
  · intro j _ hj; refine Finset.sum_eq_zero fun e _ => ?_
    rw [Matrix.one_apply_ne (Ne.symm hj)]; ring
  · simp

lemma form_one {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → ℂ) :
    form (1 : Matrix ι ι ℂ) t = ((∑ i, ‖t i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [form]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, cn]; ring
  · intro j _ hj; rw [Matrix.one_apply_ne (Ne.symm hj)]; ring
  · simp

/-- Decomposition of the product value into the centered part and the local parts. -/
lemma pv_decomp (hd : 0 < d) (M : Bip d) (x y : Vec d) (hx : vecSq x = 1) (hy : vecSq y = 1) :
    productValue M x y = productValue (centered M) x y + (form (localA M) x).re +
      (form (localB M) y).re + (alpha M).re := by
  have e : M = centered M + (1 / (d : ℂ)) • tensorOp (trace1 M) 1 +
      (1 / (d : ℂ)) • tensorOp 1 (trace0 M) - alpha M • 1 := by
    unfold centered project; abel
  have hxy : (∑ i, ‖tensorVec x y i‖ ^ 2) = 1 := by rw [sq_tensor, hx, hy, one_mul]
  conv_lhs => rw [e]
  rw [pv_eq, pv_eq, form_sub, form_add, form_add, form_smul, form_smul, form_smul, form_tA, form_tB,
    form_one, hxy, hx, hy]
  unfold localA localB
  rw [form_sub, form_sub, form_smul, form_smul, form_smul, form_smul, form_one, form_one]
  have hx' : (∑ i, ‖x i‖ ^ 2) = 1 := hx
  have hy' : (∑ i, ‖y i‖ ^ 2) = 1 := hy
  rw [hx', hy']
  simp only [Complex.ofReal_one, mul_one, one_mul, Complex.add_re, Complex.sub_re]
  ring

lemma sum_sq_le_card {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ‖∑ c, z c‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ c, ‖z c‖ ^ 2 := by
  have h1 : ‖∑ c, z c‖ ≤ ∑ c, ‖z c‖ := norm_sum_le _ _
  have h2 : (∑ c, ‖z c‖ * 1) ^ 2 ≤ (∑ c, ‖z c‖ ^ 2) * (∑ _c : ι, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  calc ‖∑ c, z c‖ ^ 2 ≤ (∑ c, ‖z c‖) ^ 2 := by gcongr
    _ ≤ _ := by linarith

lemma fsq_trace1_le (M : Bip d) : fsq (trace1 M) ≤ d * fsq M := by
  have h : ∀ a b, ‖trace1 M a b‖ ^ 2 ≤ d * ∑ c, ‖M (a, c) (b, c)‖ ^ 2 := by
    intro a b
    have := sum_sq_le_card (fun c => M (a, c) (b, c))
    simpa [trace1] using this
  calc fsq (trace1 M) ≤ ∑ a, ∑ b, (d : ℝ) * ∑ c, ‖M (a, c) (b, c)‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
    _ = d * ∑ a, ∑ c, ∑ b, ‖M (a, c) (b, c)‖ ^ 2 := by
        simp only [← Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ d * fsq M := by
        gcongr
        simp only [fsq, Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun b _ => ?_
        exact Finset.single_le_sum (f := fun e => ‖M (a, c) (b, e)‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ c)

lemma fsq_trace0_le (M : Bip d) : fsq (trace0 M) ≤ d * fsq M := by
  have h : ∀ c e, ‖trace0 M c e‖ ^ 2 ≤ d * ∑ a, ‖M (a, c) (a, e)‖ ^ 2 := by
    intro c e
    have := sum_sq_le_card (fun a => M (a, c) (a, e))
    simpa [trace0] using this
  calc fsq (trace0 M) ≤ ∑ c, ∑ e, (d : ℝ) * ∑ a, ‖M (a, c) (a, e)‖ ^ 2 :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun e _ => h c e
    _ = d * ∑ a, ∑ c, ∑ e, ‖M (a, c) (a, e)‖ ^ 2 := by
        simp only [← Finset.mul_sum]; congr 1
        have hc : ∀ c, (∑ e, ∑ a, ‖M (a, c) (a, e)‖ ^ 2) = ∑ a, ∑ e, ‖M (a, c) (a, e)‖ ^ 2 :=
          fun c => Finset.sum_comm
        simp only [hc]
        exact Finset.sum_comm
    _ ≤ d * fsq M := by
        gcongr
        simp only [fsq, Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
        refine le_trans ?_ (Finset.single_le_sum (f := fun b => ∑ e, ‖M (a, c) (b, e)‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
        exact le_rfl

/-- Removing the trace part does not increase the Frobenius norm. -/
lemma fsq_sub_scalar_le (A : Op d) (a : ℂ) (ha : A.trace = (d : ℂ) * a) :
    fsq (A - a • (1 : Op d)) ≤ fsq A := by
  have e := fsq_add A (-(a • (1 : Op d)))
  rw [← sub_eq_add_neg] at e
  have h1 : ip A (-(a • (1 : Op d))) = -((d : ℂ) * (a * star a)) := by
    rw [show -(a • (1 : Op d)) = (-a) • (1 : Op d) by rw [neg_smul], ip_smul]
    have : ip A (1 : Op d) = star A.trace := by
      simp only [ip, Matrix.one_apply, Matrix.trace, Matrix.diag, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    rw [this, ha, star_mul', Complex.star_def, Complex.conj_natCast]; ring
  have h2 : fsq (-(a • (1 : Op d))) = d * ‖a‖ ^ 2 := by
    simp only [fsq, Matrix.neg_apply, norm_neg, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [show (d : ℝ) * ‖a‖ ^ 2 = ∑ _i : Fin d, ‖a‖ ^ 2 by simp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [e, h1, h2]
  have : (-( (d : ℂ) * (a * star a))).re = -(d * ‖a‖ ^ 2) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
  rw [this]
  nlinarith [sq_nonneg ‖a‖, (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

lemma frob_localA_le (hd : 0 < d) (M : Bip d) (hF : frob M ≤ 1) :
    frob (localA M) ≤ 1 / Real.sqrt d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hfM : fsq M ≤ 1 := by
    have := frob_sq M; nlinarith [frob_nonneg M]
  have htr : ((1 / (d : ℂ)) • trace1 M).trace = (d : ℂ) * alpha M := by
    rw [Matrix.trace_smul, trace_trace1, alpha, smul_eq_mul]; field_simp
  have h1 := fsq_sub_scalar_le _ _ htr
  have h2 : fsq ((1 / (d : ℂ)) • trace1 M) = (1 / (d : ℝ)) ^ 2 * fsq (trace1 M) := by
    simp only [fsq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    congr 1; simp [norm_div]
  have h3 := fsq_trace1_le M
  have h4 : fsq (localA M) ≤ 1 / d := by
    unfold localA
    calc fsq ((1 / (d : ℂ)) • trace1 M - alpha M • 1) ≤ fsq ((1 / (d : ℂ)) • trace1 M) := h1
      _ = (1 / (d : ℝ)) ^ 2 * fsq (trace1 M) := h2
      _ ≤ (1 / (d : ℝ)) ^ 2 * (d * 1) := by gcongr; nlinarith
      _ = 1 / d := by field_simp
  rw [frob_eq, show 1 / Real.sqrt d = Real.sqrt (1 / d) by rw [Real.sqrt_div' 1 hd'.le, Real.sqrt_one]]
  exact Real.sqrt_le_sqrt h4

lemma frob_localB_le (hd : 0 < d) (M : Bip d) (hF : frob M ≤ 1) :
    frob (localB M) ≤ 1 / Real.sqrt d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hfM : fsq M ≤ 1 := by
    have := frob_sq M; nlinarith [frob_nonneg M]
  have htr : ((1 / (d : ℂ)) • trace0 M).trace = (d : ℂ) * alpha M := by
    rw [Matrix.trace_smul, trace_trace0, alpha, smul_eq_mul]; field_simp
  have h1 := fsq_sub_scalar_le _ _ htr
  have h2 : fsq ((1 / (d : ℂ)) • trace0 M) = (1 / (d : ℝ)) ^ 2 * fsq (trace0 M) := by
    simp only [fsq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    congr 1; simp [norm_div]
  have h3 := fsq_trace0_le M
  have h4 : fsq (localB M) ≤ 1 / d := by
    unfold localB
    calc fsq ((1 / (d : ℂ)) • trace0 M - alpha M • 1) ≤ fsq ((1 / (d : ℂ)) • trace0 M) := h1
      _ = (1 / (d : ℝ)) ^ 2 * fsq (trace0 M) := h2
      _ ≤ (1 / (d : ℝ)) ^ 2 * (d * 1) := by gcongr; nlinarith
      _ = 1 / d := by field_simp
  rw [frob_eq, show 1 / Real.sqrt d = Real.sqrt (1 / d) by rw [Real.sqrt_div' 1 hd'.le, Real.sqrt_one]]
  exact Real.sqrt_le_sqrt h4

end L56

namespace L56

open Matrix

variable {d : ℕ}

lemma form_eq_dot {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) (t : ι → ℂ) :
    form X t = star t ⬝ᵥ (X *ᵥ t) := by
  simp only [form, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma form_conj {ι κ : Type*} [Fintype ι] [Fintype κ] (C : Matrix κ κ ℂ) (T : Matrix κ ι ℂ)
    (t : ι → ℂ) : form (Tᴴ * C * T) t = form C (T *ᵥ t) := by
  rw [form_eq_dot, form_eq_dot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

lemma tensor_mulVec (U V : Op d) (x y : Vec d) :
    tensorOp U V *ᵥ tensorVec x y = tensorVec (U *ᵥ x) (V *ᵥ y) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, tensorOp, tensorVec, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

lemma pv_rotate (C : Bip d) (U V : Op d) (x y : Vec d) :
    productValue (locallyRotate C U V) x y = productValue C (U *ᵥ x) (V *ᵥ y) := by
  rw [pv_eq, pv_eq, locallyRotate, form_conj, tensor_mulVec]

lemma vecSq_eq_dot (x : Vec d) : (vecSq x : ℂ) = star x ⬝ᵥ x := by
  simp only [vecSq, dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cn]

lemma vecSq_unitary {U : Op d} (hU : Uᴴ * U = 1) (x : Vec d) : vecSq (U *ᵥ x) = vecSq x := by
  have h : (vecSq (U *ᵥ x) : ℂ) = vecSq x := by
    rw [vecSq_eq_dot, vecSq_eq_dot, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hU, Matrix.vecMul_one]
  exact_mod_cast h

end L56

namespace L56

open Matrix

variable {d : ℕ}

lemma unit_rows {V : Op d} (hV : V * Vᴴ = 1) (k l : Fin d) :
    (∑ c, star (V k c) * V l c) = if l = k then 1 else 0 := by
  have := congrFun (congrFun hV l) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
  rw [← this]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _

lemma rot_apply (C : Bip d) (U V : Op d) (a b : Fin d × Fin d) :
    locallyRotate C U V a b = ∑ p, ∑ q, star (U p.1 a.1 * V p.2 a.2) * C p q * (U q.1 b.1 * V q.2 b.2) := by
  simp only [locallyRotate, Matrix.mul_apply, Matrix.conjTranspose_apply, tensorOp, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma trace1_rotate (C : Bip d) (U V : Op d) (hV : V * Vᴴ = 1) (a b : Fin d) :
    trace1 (locallyRotate C U V) a b = ∑ i, ∑ j, star (U i a) * trace1 C i j * U j b := by
  simp only [trace1, rot_apply]
  set F : (Fin d × Fin d) → (Fin d × Fin d) → ℂ := fun p q => star (U p.1 a) * C p q * U q.1 b
  calc (∑ c, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
        star (U p.1 a * V p.2 c) * C p q * (U q.1 b * V q.2 c))
      = ∑ c, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, F p q * (star (V p.2 c) * V q.2 c) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => ?_
        simp only [F]; rw [star_mul']; ring
    _ = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, ∑ c, F p q * (star (V p.2 c) * V q.2 c) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, F p q * (if q.2 = p.2 then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum, unit_rows hV]
    _ = ∑ i, ∑ k, ∑ j, F (i, k) (j, k) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    _ = ∑ i, ∑ j, star (U i a) * (∑ k, C (i, k) (j, k)) * U j b := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [F, Finset.mul_sum, Finset.sum_mul]

end L56

namespace L56

open Matrix

variable {d : ℕ}

lemma trace0_rotate (C : Bip d) (U V : Op d) (hU : U * Uᴴ = 1) (c e : Fin d) :
    trace0 (locallyRotate C U V) c e = ∑ k, ∑ l, star (V k c) * trace0 C k l * V l e := by
  simp only [trace0, rot_apply]
  set F : (Fin d × Fin d) → (Fin d × Fin d) → ℂ := fun p q => star (V p.2 c) * C p q * V q.2 e
  calc (∑ a, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
        star (U p.1 a * V p.2 c) * C p q * (U q.1 a * V q.2 e))
      = ∑ a, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, F p q * (star (U p.1 a) * U q.1 a) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => ?_
        simp only [F]; rw [star_mul']; ring
    _ = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, ∑ a, F p q * (star (U p.1 a) * U q.1 a) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, F p q * (if q.1 = p.1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum, unit_rows hU]
    _ = ∑ i, ∑ k, ∑ l, F (i, k) (i, l) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type]
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
    _ = ∑ k, ∑ l, star (V k c) * (∑ i, C (i, k) (i, l)) * V l e := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [F, Finset.mul_sum, Finset.sum_mul]

lemma alpha_sub (X Y : Bip d) : alpha (X - Y) = alpha X - alpha Y := by
  simp [alpha, Matrix.trace_sub, sub_div]

lemma project_sub (X Y : Bip d) : project (X - Y) = project X - project Y := by
  unfold project
  rw [trace1_sub, trace0_sub, alpha_sub]
  have h1 : tensorOp (trace1 X - trace1 Y) (1 : Op d) = tensorOp (trace1 X) 1 - tensorOp (trace1 Y) 1 := by
    ext i j; simp [tensorOp, sub_mul]
  have h2 : tensorOp (1 : Op d) (trace0 X - trace0 Y) = tensorOp 1 (trace0 X) - tensorOp 1 (trace0 Y) := by
    ext i j; simp [tensorOp, mul_sub]
  rw [h1, h2, smul_sub, smul_sub, sub_smul]
  abel

lemma project_eq_self (R : Bip d) (h1 : trace1 R = 0) (h0 : trace0 R = 0) : project R = R := by
  have ha : alpha R = 0 := by
    simp [alpha, ← trace_trace1, h1]
  unfold project
  rw [h1, h0, ha]
  have : tensorOp (0 : Op d) (1 : Op d) = 0 := by ext i j; simp [tensorOp]
  have h' : tensorOp (1 : Op d) (0 : Op d) = 0 := by ext i j; simp [tensorOp]
  rw [this, h']; simp

lemma herm_trace1 {X : Bip d} (hX : X.IsHermitian) : (trace1 X).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, trace1, star_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := congrFun (congrFun hX (a, c)) (b, c)
  rw [Matrix.conjTranspose_apply] at this; exact this

lemma herm_trace0 {X : Bip d} (hX : X.IsHermitian) : (trace0 X).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, trace0, star_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := congrFun (congrFun hX (c, a)) (c, b)
  rw [Matrix.conjTranspose_apply] at this; exact this

lemma herm_tensor {A B : Op d} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (tensorOp A B).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, tensorOp, star_mul']
  rw [← Matrix.conjTranspose_apply A, ← Matrix.conjTranspose_apply B, hA.eq, hB.eq]

lemma alpha_real {X : Bip d} (hX : X.IsHermitian) : star (alpha X) = alpha X := by
  have ht : star X.trace = X.trace := by
    rw [← Matrix.trace_conjTranspose, hX.eq]
  simp only [alpha, star_div₀, ht, star_pow, star_natCast]

lemma herm_smul {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {c : ℂ}
    (hc : star c = c) : (c • A).IsHermitian := by
  unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, hA.eq, hc]

lemma herm_project {X : Bip d} (hX : X.IsHermitian) : (project X).IsHermitian := by
  unfold project
  have hs : star (1 / (d : ℂ)) = 1 / (d : ℂ) := by simp
  refine ((hX.sub ?_).sub ?_).add ?_
  · exact herm_smul (herm_tensor (herm_trace1 hX) Matrix.isHermitian_one) hs
  · exact herm_smul (herm_tensor Matrix.isHermitian_one (herm_trace0 hX)) hs
  · exact herm_smul Matrix.isHermitian_one (alpha_real hX)

end L56

namespace L56

open Matrix

variable {d : ℕ}

lemma herm_rotate {C : Bip d} (hC : C.IsHermitian) (U V : Op d) :
    (locallyRotate C U V).IsHermitian := by
  unfold Matrix.IsHermitian locallyRotate
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC.eq,
    Matrix.mul_assoc]

lemma cut_herm (X : Bip d) (hX : X.IsHermitian) (cut : ℝ) :
    (Matrix.of fun i j => if ‖X i j‖ > cut then 0 else X i j).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  have hij : X j i = star (X i j) := by
    have := congrFun (congrFun hX j) i
    rw [Matrix.conjTranspose_apply] at this; exact this.symm
  rw [hij, norm_star]
  split_ifs <;> simp

lemma herm_flat (p : FlatParameters) (δ : ℝ) {C : Bip d} (hC : C.IsHermitian) (U V : Op d) :
    (flatPart p δ C U V).IsHermitian := by
  have hR := herm_rotate hC U V
  unfold flatPart
  simp only
  by_cases h : flatSmall p δ d
  · simp only [h, ↓reduceIte]; exact hR
  · simp only [h, ↓reduceIte]
    exact cut_herm _ hR _

lemma maxEntry_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : 0 ≤ maxEntry M := by
  unfold maxEntry
  exact le_trans (le_of_eq rfl) (Finset.le_sup' (fun a : Option (ι × ι) =>
    match a with | none => 0 | some (i,j) => ‖M i j‖) (Finset.mem_univ none))

section Struct
variable (p : FlatParameters) (δ : ℝ) (hd : 0 < d) (M : Bip d) (U V : Op d)
  (hM : M.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)

include hd hU hV in
lemma rot_traces : trace1 (locallyRotate (centered M) U V) = 0 ∧
    trace0 (locallyRotate (centered M) U V) = 0 := by
  have hU1 : U * Uᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.1 hU; rwa [Matrix.star_eq_conjTranspose] at this
  have hV1 : V * Vᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.1 hV; rwa [Matrix.star_eq_conjTranspose] at this
  constructor
  · ext a b
    rw [trace1_rotate _ _ _ hV1, centered, trace1_project hd]; simp
  · ext a b
    rw [trace0_rotate _ _ _ hU1, centered, trace0_project hd]; simp

include hd hU hV in
lemma D_eq : reductionD p δ M U V =
    locallyRotate (centered M) U V - project (tailPart p δ (centered M) U V) := by
  obtain ⟨h1, h0⟩ := rot_traces hd M U V hU hV
  unfold reductionD
  have hf : flatPart p δ (centered M) U V =
      locallyRotate (centered M) U V - tailPart p δ (centered M) U V := by
    unfold tailPart; abel
  rw [hf, project_sub, project_eq_self _ h1 h0]

include hd hM in
lemma D_flat : FlatInput (reductionD p δ M U V) (reductionGamma (reductionD p δ M U V)) := by
  have hC : (centered M).IsHermitian := herm_project hM
  refine ⟨herm_project (herm_flat p δ hC U V), trace0_project hd _, trace1_project hd _, le_refl _⟩

end Struct

end L56

namespace L56

lemma norm_diskClip_le {κ : ℝ} (hκ : 0 ≤ κ) (z : ℂ) : ‖diskClip κ z‖ ≤ κ := by
  unfold diskClip
  split_ifs with h
  · exact h
  · replace h := not_le.mp h
    have hz : 0 < ‖z‖ := lt_of_le_of_lt hκ h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hκ hz.le), div_mul_cancel₀ _ hz.ne']

lemma dist_diskClip_le {κ : ℝ} (hκ : 0 ≤ κ) (z w : ℂ) (hz : ‖z‖ ≤ κ) :
    ‖z - diskClip κ w‖ ≤ 2 * ‖z - w‖ := by
  unfold diskClip
  split_ifs with h
  · nlinarith [norm_nonneg (z - w)]
  · replace h := not_le.mp h
    have hw : 0 < ‖w‖ := lt_of_le_of_lt hκ h
    have h1 : ‖w - (κ / ‖w‖ : ℝ) • w‖ = ‖w‖ - κ := by
      rw [show w - (κ / ‖w‖ : ℝ) • w = ((1 - κ / ‖w‖ : ℝ)) • w by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_nonneg]
      · field_simp
      · rw [sub_nonneg, div_le_one hw]; exact h.le
    have h2 : ‖w‖ - κ ≤ ‖z - w‖ := by
      have := norm_sub_norm_le w z
      rw [norm_sub_rev] at this; linarith
    calc ‖z - (κ / ‖w‖ : ℝ) • w‖ = ‖(z - w) + (w - (κ / ‖w‖ : ℝ) • w)‖ := by congr 1; abel
      _ ≤ ‖z - w‖ + ‖w - (κ / ‖w‖ : ℝ) • w‖ := norm_add_le _ _
      _ ≤ 2 * ‖z - w‖ := by rw [h1]; linarith

lemma round_bounds {x h κ : ℝ} {N : ℕ} (hh : 0 < h) (hx : |x| ≤ κ) (hN : 2 * κ / h + 1 ≤ N) :
    0 ≤ round (x / h) + N ∧ round (x / h) + N < 2 * N + 1 := by
  have hr := abs_sub_round (x / h)
  have hxh : |x / h| ≤ κ / h := by rw [abs_div, abs_of_pos hh]; exact div_le_div_of_nonneg_right hx hh.le
  have hκh : 0 ≤ κ / h := le_trans (abs_nonneg _) hxh
  rw [abs_le] at hxh
  rw [abs_le] at hr
  have h2 : (2 * κ / h) = 2 * (κ / h) := by ring
  constructor
  · have : (-(N : ℝ)) ≤ (round (x / h) : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) ≤ (round (x / h) : ℝ) + N)
  · have : ((round (x / h) : ℝ) + N) < 2 * N + 1 := by linarith
    exact_mod_cast this

lemma diskNet_isNet {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) : IsDiskNet (diskNet κ ε) κ ε := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · unfold diskNet at hz
    rw [List.mem_toFinset] at hz
    unfold diskGrid at hz
    simp only [List.mem_flatMap, List.mem_map] at hz
    obtain ⟨a, -, b, -, rfl⟩ := hz
    exact norm_diskClip_le hκ _
  · set N := Nat.ceil (4 * κ / ε) + 1 with hNdef
    set h := ε / 2 with hh
    have hh0 : 0 < h := by positivity
    have hN : 2 * κ / h + 1 ≤ N := by
      have := Nat.le_ceil (4 * κ / ε)
      rw [hNdef]; push_cast
      have e : 2 * κ / h = 4 * κ / ε := by rw [hh]; field_simp; ring
      rw [e]; linarith
    have hre : |z.re| ≤ κ := le_trans (Complex.abs_re_le_norm z) hz
    have him : |z.im| ≤ κ := le_trans (Complex.abs_im_le_norm z) hz
    obtain ⟨ha0, ha1⟩ := round_bounds hh0 hre hN
    obtain ⟨hb0, hb1⟩ := round_bounds hh0 him hN
    set a := (round (z.re / h) + N).toNat
    set b := (round (z.im / h) + N).toNat
    have hac : ((a : ℝ) - N) = (round (z.re / h) : ℝ) := by
      have : ((a : ℤ) : ℝ) = ((round (z.re / h) + N : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg ha0]
      push_cast at this; linarith
    have hbc : ((b : ℝ) - N) = (round (z.im / h) : ℝ) := by
      have : ((b : ℤ) : ℝ) = ((round (z.im / h) + N : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg hb0]
      push_cast at this; linarith
    set w : ℂ := ((((a : ℝ) - N) * ε / 2 : ℝ) : ℂ) + Complex.I * (((b : ℝ) - N) * ε / 2)
    refine ⟨diskClip κ w, ?_, ?_⟩
    · unfold diskNet; rw [List.mem_toFinset]; unfold diskGrid
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨a, ?_, b, ?_, rfl⟩
      · have : (a : ℤ) < 2 * N + 1 := by rw [Int.toNat_of_nonneg ha0]; exact ha1
        have ha' : a < 2 * N + 1 := by exact_mod_cast this
        simp
        exact Nat.lt_succ_iff.mp ha'
      · have : (b : ℤ) < 2 * N + 1 := by rw [Int.toNat_of_nonneg hb0]; exact hb1
        have hb' : b < 2 * N + 1 := by exact_mod_cast this
        simp
        exact Nat.lt_succ_iff.mp hb'
    · have hzw : ‖z - w‖ ≤ ε / 2 := by
        have hwre : w.re = ((a : ℝ) - N) * ε / 2 := by simp [w]
        have hwim : w.im = ((b : ℝ) - N) * ε / 2 := by simp [w]
        have e1 : |(z - w).re| ≤ h / 2 := by
          rw [Complex.sub_re, hwre, hac]
          have hr := abs_sub_round (z.re / h)
          have : z.re - (round (z.re / h) : ℝ) * ε / 2 = h * (z.re / h - round (z.re / h)) := by
            rw [hh]; field_simp
          rw [this, abs_mul, abs_of_pos hh0]
          nlinarith
        have e2 : |(z - w).im| ≤ h / 2 := by
          rw [Complex.sub_im, hwim, hbc]
          have hr := abs_sub_round (z.im / h)
          have : z.im - (round (z.im / h) : ℝ) * ε / 2 = h * (z.im / h - round (z.im / h)) := by
            rw [hh]; field_simp
          rw [this, abs_mul, abs_of_pos hh0]
          nlinarith
        calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
          _ ≤ h / 2 + h / 2 := add_le_add e1 e2
          _ ≤ ε / 2 := by rw [hh]; linarith
      calc ‖z - diskClip κ w‖ ≤ 2 * ‖z - w‖ := dist_diskClip_le hκ z w hz
        _ ≤ ε := by linarith

end L56

namespace L56

open Matrix

variable {d : ℕ}

/-- The unit-sphere product values. -/
def SV (Y : Bip d) : Set ℝ := {v | ∃ x y : Vec d, vecSq x = 1 ∧ vecSq y = 1 ∧ v = productValue Y x y}

lemma vecSq_first (hd : 0 < d) : vecSq (firstVector d) = 1 := by
  unfold vecSq firstVector
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

lemma SV_nonempty (hd : 0 < d) (Y : Bip d) : (SV Y).Nonempty :=
  ⟨_, firstVector d, firstVector d, vecSq_first hd, vecSq_first hd, rfl⟩

lemma SV_bdd (Y : Bip d) : BddAbove (SV Y) := by
  refine ⟨frob Y, ?_⟩
  rintro v ⟨x, y, hx, hy, rfl⟩
  exact le_trans (le_abs_self _) (abs_pv_le Y x y hx hy)

lemma le_sv {Y : Bip d} {x y : Vec d} (hx : vecSq x = 1) (hy : vecSq y = 1) :
    productValue Y x y ≤ sSup (SV Y) := le_csSup (SV_bdd Y) ⟨x, y, hx, hy, rfl⟩

lemma trace_pure (M : Bip d) (x y : Vec d) :
    (M * productDensity x y).trace.re = productValue M x y := by
  rw [pv_eq]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, productDensity, QuantumSepPoly.Frobenius.pure, form]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma support_eq (hd : 0 < d) (M : Bip d) : support M = sSup (SV M) := by
  unfold support
  set f : Bip d → ℝ := fun R => (M * R).trace.re
  have hlin : IsLinearMap ℝ f := by
    constructor
    · intro R S; simp [f, Matrix.mul_add, Matrix.trace_add]
    · intro r R
      simp only [f, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [show (r • (M * R).trace) = ((r : ℂ) * (M * R).trace) by rw [Complex.real_smul]]
      simp [Complex.mul_re]
  have hsub : Sep d ⊆ {R | f R ≤ sSup (SV M)} := by
    apply convexHull_min
    · rintro R ⟨x, y, hx, hy, rfl⟩
      show f _ ≤ _
      simp only [f, trace_pure]
      exact le_sv hx hy
    · exact convex_halfSpace_le hlin _
  have hne : (f '' Sep d).Nonempty := by
    refine ⟨_, productDensity (firstVector d) (firstVector d), subset_convexHull ℝ _
      ⟨_, _, vecSq_first hd, vecSq_first hd, rfl⟩, rfl⟩
  apply le_antisymm
  · apply csSup_le hne
    rintro v ⟨R, hR, rfl⟩
    exact hsub hR
  · apply csSup_le (SV_nonempty hd M)
    rintro v ⟨x, y, hx, hy, rfl⟩
    apply le_csSup
    · refine ⟨sSup (SV M), ?_⟩
      rintro w ⟨R, hR, rfl⟩
      exact hsub hR
    · exact ⟨productDensity x y, subset_convexHull ℝ _ ⟨x, y, hx, hy, rfl⟩, trace_pure M x y⟩

lemma pv_scale (Y : Bip d) (c : ℝ) (x y : Vec d) :
    productValue Y (fun i => (c : ℂ) * x i) (fun i => (c : ℂ) * y i) = c ^ 4 * productValue Y x y := by
  rw [pv_eq, pv_eq]
  have : form Y (tensorVec (fun i => (c : ℂ) * x i) (fun i => (c : ℂ) * y i)) =
      ((c ^ 4 : ℝ) : ℂ) * form Y (tensorVec x y) := by
    simp only [form, tensorVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]

lemma vecSq_scale (c : ℝ) (x : Vec d) : vecSq (fun i => (c : ℂ) * x i) = c ^ 2 * vecSq x := by
  simp only [vecSq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

lemma sphere_eq (hd : 0 < d) (D : Bip d) : sphereValue D = sSup (SV D) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd'
  have hs2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd'.le
  unfold sphereValue
  congr 1
  ext v
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨fun i => ((1 / Real.sqrt d : ℝ) : ℂ) * x i, fun i => ((1 / Real.sqrt d : ℝ) : ℂ) * y i,
      ?_, ?_, ?_⟩
    · rw [vecSq_scale, hx, div_pow, hs2]; field_simp
    · rw [vecSq_scale, hy, div_pow, hs2]; field_simp
    · rw [pv_scale, Q]
      rw [show (1 / Real.sqrt d) ^ 4 = 1 / (d : ℝ) ^ 2 by
        rw [div_pow, one_pow, show Real.sqrt d ^ 4 = (Real.sqrt d ^ 2) ^ 2 by ring, hs2]]
      ring
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨fun i => ((Real.sqrt d : ℝ) : ℂ) * x i, fun i => ((Real.sqrt d : ℝ) : ℂ) * y i, ?_, ?_, ?_⟩
    · rw [vecSq_scale, hx, hs2, mul_one]
    · rw [vecSq_scale, hy, hs2, mul_one]
    · rw [Q, pv_scale, show Real.sqrt d ^ 4 = (Real.sqrt d ^ 2) ^ 2 by ring, hs2]
      field_simp

end L56

namespace L56

open Matrix

variable {d : ℕ}

lemma opt_eq (hd : 0 < d) (D : Bip d) (η : ℝ) (hs : 0 < cspScale (reductionGamma D) η)
    (hE : (alphabet (reductionGamma D) η).Nonempty) :
    cspOPT (reductionInstance hd D η) = 1 / 2 + discreteValue D (discLambda (reductionGamma D) η)
      (alphabet (reductionGamma D) η) / (2 * cspScale (reductionGamma D) η) := by
  set γ := reductionGamma D
  set lam := discLambda γ η
  set s := cspScale γ η
  set E := alphabet γ η
  let g : (Fin d → ReductionSymbol γ η) → ℝ := fun z =>
    penalty D lam (fun i => (z i).val.1) (fun i => (z i).val.2)
  let f : ℝ → ℝ := fun v => 1 / 2 + v / (2 * s)
  have hDV : {v | ∃ x y : Vec d, (∀ i, x i ∈ E) ∧ (∀ i, y i ∈ E) ∧ v = penalty D lam x y} =
      Set.range g := by
    ext v
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      exact ⟨fun i => ⟨(x i, y i), hx i, hy i⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨fun i => (z i).val.1, fun i => (z i).val.2, fun i => (z i).property.1,
        fun i => (z i).property.2, rfl⟩
  have hcsp : Set.range (cspValue (reductionInstance hd D η)) = f '' Set.range g := by
    rw [← Set.range_comp]
    congr 1
    funext z
    exact QuantumSepPoly.Frobenius.lemma_5_5 d hd D η z
  obtain ⟨e, he⟩ := hE
  have hne : (Set.range g).Nonempty := ⟨_, ⟨fun _ => ⟨(e, e), he, he⟩, rfl⟩⟩
  have hbdd : BddAbove (Set.range g) := (Set.finite_range g).bddAbove
  have hmono : Monotone f := by
    intro a b hab; simp only [f]; gcongr
  have hcont : ContinuousAt f (sSup (Set.range g)) := by
    simp only [f]; fun_prop
  unfold cspOPT discreteValue
  rw [hcsp, hDV, ← hmono.map_csSup_of_continuousAt hcont hne hbdd]

end L56

namespace L56

open Matrix

variable {d : ℕ}

section Key
variable (p : FlatParameters) (δ : ℝ) (hd : 0 < d) (M : Bip d) (U V : Op d)
  (hM : M.IsHermitian) (hF : frob M ≤ 1) (hδ : 0 < δ)
  (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
  (hsuccess : flattenSuccess p δ (centered M) U V)

include hd hF in
lemma loc_bound (x y : Vec d) (hx : vecSq x = 1) (hy : vecSq y = 1) :
    |productValue M x y - (alpha M).re - productValue (centered M) x y| ≤ 2 / Real.sqrt d := by
  rw [pv_decomp hd M x y hx hy]
  have hA := le_trans (Complex.abs_re_le_norm _) (le_trans (norm_form_le (localA M) x hx)
    (frob_localA_le hd M hF))
  have hB := le_trans (Complex.abs_re_le_norm _) (le_trans (norm_form_le (localB M) y hy)
    (frob_localB_le hd M hF))
  have e : productValue (centered M) x y + (form (localA M) x).re + (form (localB M) y).re +
      (alpha M).re - (alpha M).re - productValue (centered M) x y =
      (form (localA M) x).re + (form (localB M) y).re := by ring
  rw [e]
  calc |(form (localA M) x).re + (form (localB M) y).re|
      ≤ |(form (localA M) x).re| + |(form (localB M) y).re| := abs_add_le _ _
    _ ≤ 1 / Real.sqrt d + 1 / Real.sqrt d := add_le_add hA hB
    _ = 2 / Real.sqrt d := by ring

include hd hF hδ hsuccess in
lemma tail_bound : frob (project (tailPart p δ (centered M) U V)) ≤ δ := by
  have h1 := frob_project_le hd (tailPart p δ (centered M) U V)
  have h2 : frob (tailPart p δ (centered M) U V) ≤ δ * frob (centered M) := hsuccess
  have h3 : frob (centered M) ≤ frob M := frob_project_le hd M
  have h4 : δ * frob (centered M) ≤ δ := by
    calc δ * frob (centered M) ≤ δ * 1 := by gcongr; linarith
      _ = δ := mul_one δ
  linarith

include hd hU hV in
lemma pv_RD (x y : Vec d) :
    productValue (locallyRotate (centered M) U V) x y =
      productValue (reductionD p δ M U V) x y +
        productValue (project (tailPart p δ (centered M) U V)) x y := by
  rw [D_eq p δ hd M U V hU hV, pv_eq, pv_eq, pv_eq, form_sub, Complex.sub_re]
  ring

include hd hM hF hδ hU hV hsuccess in
lemma key_ineq :
    |sSup (SV M) - (alpha M).re - sSup (SV (reductionD p δ M U V))| ≤ δ + 2 / Real.sqrt d := by
  have hU1 : U * Uᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.1 hU; rwa [Matrix.star_eq_conjTranspose] at this
  have hU2 : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hU; rwa [Matrix.star_eq_conjTranspose] at this
  have hV1 : V * Vᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.1 hV; rwa [Matrix.star_eq_conjTranspose] at this
  have hV2 : Vᴴ * V = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hV; rwa [Matrix.star_eq_conjTranspose] at this
  have hT := tail_bound p δ hd M U V hF hδ hsuccess
  set D := reductionD p δ M U V
  set T := project (tailPart p δ (centered M) U V)
  -- upper bound for `SV M`
  have h1 : sSup (SV M) ≤ (alpha M).re + sSup (SV D) + (δ + 2 / Real.sqrt d) := by
    apply csSup_le (SV_nonempty hd M)
    rintro v ⟨x, y, hx, hy, rfl⟩
    have hx' : vecSq (Uᴴ *ᵥ x) = 1 := by
      rw [vecSq_unitary (by rw [Matrix.conjTranspose_conjTranspose]; exact hU1), hx]
    have hy' : vecSq (Vᴴ *ᵥ y) = 1 := by
      rw [vecSq_unitary (by rw [Matrix.conjTranspose_conjTranspose]; exact hV1), hy]
    have e1 : productValue (centered M) x y =
        productValue (locallyRotate (centered M) U V) (Uᴴ *ᵥ x) (Vᴴ *ᵥ y) := by
      rw [pv_rotate, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hU1, hV1, Matrix.one_mulVec,
        Matrix.one_mulVec]
    rw [pv_RD p δ hd M U V hU hV] at e1
    have hl := loc_bound hd M hF x y hx hy
    have hTb := le_trans (le_abs_self _) (le_trans (abs_pv_le T _ _ hx' hy') hT)
    have hDb := le_sv (Y := D) hx' hy'
    rw [abs_le] at hl
    linarith
  -- upper bound for `SV D`
  have h2 : sSup (SV D) ≤ sSup (SV M) - (alpha M).re + (δ + 2 / Real.sqrt d) := by
    apply csSup_le (SV_nonempty hd D)
    rintro v ⟨x, y, hx, hy, rfl⟩
    have hx' : vecSq (U *ᵥ x) = 1 := by rw [vecSq_unitary hU2, hx]
    have hy' : vecSq (V *ᵥ y) = 1 := by rw [vecSq_unitary hV2, hy]
    have e1 := pv_RD p δ hd M U V hU hV x y
    rw [pv_rotate] at e1
    have hl := loc_bound hd M hF _ _ hx' hy'
    have hTb := neg_abs_le (productValue T x y)
    have hTb' := le_trans (abs_pv_le T x y hx hy) hT
    have hMb := le_sv (Y := M) hx' hy'
    rw [abs_le] at hl
    linarith
  rw [abs_le]
  constructor <;> linarith

end Key

end L56

open L56 in
theorem solution (p : FlatParameters) (η δ : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1/2) (d : ℕ) (hd : 0 < d) (M : Bip d) (U V : Op d)
    (hM : M.IsHermitian) (hF : frob M ≤ 1)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hsuccess : flattenSuccess p δ (centered M) U V)
    (hdim : discDelta (reductionGamma (reductionD p δ M U V)) η ≤ d) :
    let D := reductionD p δ M U V
    let γ := reductionGamma D
    |support M - ((alpha M).re + 2*cspScale γ η * (cspOPT (reductionInstance hd D η) - 1/2))| ≤
      δ + η + 2/Real.sqrt (d : ℝ) := by
  intro D γ
  obtain ⟨C, k, hC, H⟩ := QuantumSepPoly.Frobenius.lemma_4_4
  have hγ : 0 ≤ γ := mul_nonneg (sq_nonneg _) (maxEntry_nonneg D)
  obtain ⟨hκ, hlam, hε, -, -, -, -, H'⟩ := H γ η hγ hη hη1
  have hnet : IsDiskNet (alphabet γ η) (discKappa γ η) (discEpsilon γ η) := diskNet_isNet hκ.le hε
  have h44 := H' d hd hdim D (D_flat p δ hd M U V hM) (alphabet γ η) hnet
  have hs : 0 < cspScale γ η := by
    unfold cspScale; positivity
  have hEne : (alphabet γ η).Nonempty := by
    obtain ⟨w, hw, -⟩ := hnet.2 0 (by rw [norm_zero]; exact hκ.le)
    exact ⟨w, hw⟩
  have hopt := opt_eq hd D η hs hEne
  have hsup := support_eq hd M
  have hsph := sphere_eq hd D
  have hkey := key_ineq p δ hd M U V hM hF hδ hU hV hsuccess
  have e : 2 * cspScale γ η * (cspOPT (reductionInstance hd D η) - 1 / 2) =
      discreteValue D (discLambda γ η) (alphabet γ η) := by
    have hs' : cspScale (reductionGamma D) η ≠ 0 := hs.ne'
    simp only [γ]
    rw [hopt]; field_simp; ring
  rw [e, hsup]
  rw [hsph] at h44
  rw [abs_le] at hkey h44 ⊢
  constructor <;> linarith [hkey.1, hkey.2, h44.1, h44.2]
