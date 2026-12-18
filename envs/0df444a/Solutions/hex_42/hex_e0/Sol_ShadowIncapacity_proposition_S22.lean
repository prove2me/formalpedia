-- Prove2me | solution 1 for ShadowIncapacity.proposition_S22
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:01:51.403603+00:00
-- url     : https://prove2.me/submissions/149a9760-4c4a-4a99-ab68-69f264810526

import Mathlib
import Definitions.hex_82.hex_32.Def_ShadowIncapacity_PPTPartner

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

noncomputable section

namespace S22aux

/-! ### `√2` and the evaluation map `ℤ[√2] → ℂ` -/

/-- `√2` as a complex number. -/
abbrev sq2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

lemma hs2 : sq2 ^ 2 = 2 := by
  rw [sq2, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma sq2_ne : sq2 ≠ 0 := by
  rw [sq2, Complex.ofReal_ne_zero]; positivity

lemma sq2_mul_self : sq2 * sq2 = ((2 : ℤ) : ℂ) := by
  rw [← pow_two, hs2]; norm_num

lemma sqrt2_lt_two : Real.sqrt 2 < 2 := by
  rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma one_lt_sqrt2 : 1 < Real.sqrt 2 := by
  rw [show (1:ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The evaluation `a + b√2 ↦ a + b·√2 ∈ ℂ`. -/
def toC : ℤ√2 →+* ℂ := Zsqrtd.lift ⟨sq2, sq2_mul_self⟩

lemma toC_apply (z : ℤ√2) : toC z = (z.re : ℂ) + (z.im : ℂ) * sq2 := by
  simp [toC]

lemma toC_real (z : ℤ√2) : toC z = (((z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2 : ℝ) : ℂ) := by
  rw [toC_apply]; push_cast; rfl

lemma star_toC (z : ℤ√2) : star (toC z) = toC z := by
  rw [toC_real]; exact Complex.conj_ofReal _

/-- `invSqrt2 · invSqrt2 = 1/2`. -/
lemma invSqrt2_sq : invSqrt2 * star invSqrt2 = 1 / 2 := by
  have h : star invSqrt2 = invSqrt2 := Complex.conj_ofReal _
  rw [h, invSqrt2, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-! ### Integer models of the building blocks -/

/-- `|ab⟩` with integer entries. -/
def kK (a b : Fin 2) (x : Fin 2 × Fin 2) : ℤ√2 := if x = (a, b) then 1 else 0

lemma ket2_eq (a b : Fin 2) (x : Fin 2 × Fin 2) : ket2 a b x = toC (kK a b x) := by
  unfold ket2 kK; split_ifs <;> simp

/-- `√2 · β_j` with integer entries. -/
def bK : Fin 4 → (Fin 2 × Fin 2) → ℤ√2 :=
  ![fun x => kK 0 0 x + kK 1 1 x, fun x => kK 0 0 x - kK 1 1 x,
    fun x => kK 0 1 x + kK 1 0 x, fun x => kK 0 1 x - kK 1 0 x]

lemma bell_eq (j : Fin 4) (x : Fin 2 × Fin 2) : bell j x = invSqrt2 * toC (bK j x) := by
  fin_cases j <;> simp [bell, bK, ket2_eq, map_add, map_sub]

/-- `2 · |β_j⟩⟨β_j|` with integer entries. -/
def BK (j : Fin 4) (x y : Fin 2 × Fin 2) : ℤ√2 := bK j x * bK j y

lemma ketbra_bell (j : Fin 4) (x y : Fin 2 × Fin 2) :
    ketbra (bell j) x y = toC (BK j x y) / 2 := by
  simp only [ketbra, Matrix.of_apply, bell_eq, BK, map_mul, star_mul', star_toC]
  have := invSqrt2_sq
  linear_combination (toC (bK j x) * toC (bK j y)) * this

/-- `4 · τ_j` with entries in `ℤ[√2]`. -/
def SK : Fin 4 → (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℤ√2 :=
  ![fun x y => 2 * (kK 0 0 x * kK 0 0 y) + BK 2 x y,
    fun x y => 2 * (kK 1 1 x * kK 1 1 y) + BK 3 x y,
    fun x y => if x = (0, 0) ∧ y = (0, 0) then ⟨2, 1⟩
      else if x = (1, 1) ∧ y = (1, 1) then ⟨2, -1⟩
      else if (x = (0, 0) ∧ y = (1, 1)) ∨ (x = (1, 1) ∧ y = (0, 0)) then ⟨0, 1⟩ else 0,
    fun x y => if x = (0, 0) ∧ y = (0, 0) then ⟨2, -1⟩
      else if x = (1, 1) ∧ y = (1, 1) then ⟨2, 1⟩
      else if (x = (0, 0) ∧ y = (1, 1)) ∨ (x = (1, 1) ∧ y = (0, 0)) then ⟨0, -1⟩ else 0]


lemma hA : ((Real.sqrt (2 + Real.sqrt 2) : ℝ) : ℂ) * ((Real.sqrt (2 + Real.sqrt 2) : ℝ) : ℂ) =
    2 + sq2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl

lemma hB : ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ) * ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ) =
    2 - sq2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [sqrt2_lt_two])]; push_cast; rfl

lemma hAB : ((Real.sqrt (2 + Real.sqrt 2) : ℝ) : ℂ) * ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ) =
    sq2 := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  congr 2
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]; norm_num

lemma hBA : ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ) * ((Real.sqrt (2 + Real.sqrt 2) : ℝ) : ℂ) =
    sq2 := by
  rw [mul_comm]; exact hAB

/-- `|χ₊⟩⟨χ₊|` in closed form. -/
lemma shield_two : shield 2 = Matrix.of fun x y : Fin 2 × Fin 2 =>
    if x = (0, 0) ∧ y = (0, 0) then (2 + sq2) / 4
    else if x = (1, 1) ∧ y = (1, 1) then (2 - sq2) / 4
    else if (x = (0, 0) ∧ y = (1, 1)) ∨ (x = (1, 1) ∧ y = (0, 0)) then sq2 / 4 else 0 := by
  ext x y
  simp only [shield, Matrix.cons_val_two]
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
    simp [ketbra, chiPlus, ket2] <;>
    first
    | linear_combination (1/4 : ℂ) * hA
    | linear_combination (1/4 : ℂ) * hB
    | linear_combination (1/4 : ℂ) * hAB
    | linear_combination (1/4 : ℂ) * hBA

/-- `|χ₋⟩⟨χ₋|` in closed form. -/
lemma shield_three : shield 3 = Matrix.of fun x y : Fin 2 × Fin 2 =>
    if x = (0, 0) ∧ y = (0, 0) then (2 - sq2) / 4
    else if x = (1, 1) ∧ y = (1, 1) then (2 + sq2) / 4
    else if (x = (0, 0) ∧ y = (1, 1)) ∨ (x = (1, 1) ∧ y = (0, 0)) then -(sq2 / 4) else 0 := by
  ext x y
  simp only [shield, Matrix.cons_val_three]
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
    simp [ketbra, chiMinus, ket2] <;>
    first
    | linear_combination (1/4 : ℂ) * hA
    | linear_combination (1/4 : ℂ) * hB
    | linear_combination (1/4 : ℂ) * hAB
    | linear_combination (1/4 : ℂ) * hBA
    | linear_combination (-1/4 : ℂ) * hAB
    | linear_combination (-1/4 : ℂ) * hBA

lemma shield_eq (j : Fin 4) (x y : Fin 2 × Fin 2) : shield j x y = toC (SK j x y) / 4 := by
  fin_cases j
  · simp only [shield, SK, Fin.zero_eta, Matrix.cons_val_zero, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply, ketbra_bell]
    simp only [ketbra, Matrix.of_apply, ket2_eq, star_toC, map_add, map_mul, map_ofNat]
    ring
  · simp only [shield, SK, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, ketbra_bell]
    simp only [ketbra, Matrix.of_apply, ket2_eq, star_toC, map_add, map_mul, map_ofNat]
    ring
  · show shield 2 x y = _
    rw [shield_two]
    simp only [SK, Matrix.of_apply]
    simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.cons_val_zero]
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;> simp [toC_apply] <;> ring
  · show shield 3 x y = _
    rw [shield_three]
    simp only [SK, Matrix.of_apply]
    simp only [Fin.reduceFinMk, Matrix.cons_val_three]
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;> simp [toC_apply] <;> ring


/-- `16 · Ω_H` in the tensor order `(AB)(A'B')`, with entries in `ℤ[√2]`. -/
def LK (p q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ℤ√2 :=
  ⟨2, -1⟩ * (BK 0 p.1 q.1 * SK 0 p.2 q.2 + BK 1 p.1 q.1 * SK 1 p.2 q.2) +
    ⟨-1, 1⟩ * (BK 2 p.1 q.1 * SK 2 p.2 q.2 + BK 3 p.1 q.1 * SK 3 p.2 q.2)

lemma OmegaHABAB_eq (p q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    OmegaHABAB p q = toC (LK p q) / 16 := by
  have h1 : (((qH / 2 : ℝ)) : ℂ) = toC ⟨2, -1⟩ / 2 := by
    rw [toC_apply, qH]; push_cast; ring
  have h2 : ((((1 - qH) / 2 : ℝ)) : ℂ) = toC ⟨-1, 1⟩ / 2 := by
    rw [toC_apply, qH]; push_cast; ring
  simp only [OmegaHABAB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, ketbra_bell, shield_eq, h1, h2, LK, map_add, map_mul]
  ring

/-- The regrouping `((a,a'),(b,b')) ↦ ((a,b),(a',b'))`. -/
def σ (x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
  ((x.1.1, x.2.1), (x.1.2, x.2.2))

lemma OmegaH_eq (x y : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    OmegaH x y = toC (LK (σ x) (σ y)) / 16 := by
  simp only [OmegaH, Matrix.of_apply, OmegaHABAB_eq, σ]

abbrev Idx := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

/-- The six vectors of the decomposition of `16 · Ω_H^Γ`. -/
def wv : Fin 6 → Idx → ℤ√2 :=
  ![fun x => if x = ((0, 0), (0, 0)) ∨ x = ((1, 0), (1, 0)) then 1 else 0,
    fun x => if x = ((0, 0), (0, 1)) ∨ x = ((1, 1), (1, 0)) then 1 else 0,
    fun x => if x = ((0, 1), (0, 0)) ∨ x = ((1, 0), (1, 1)) then 1 else 0,
    fun x => if x = ((0, 1), (0, 1)) then 1 else if x = ((1, 1), (1, 1)) then -1 else 0,
    fun x => if x = ((0, 0), (1, 0)) then ⟨0, 1⟩
      else if x = ((1, 0), (0, 0)) ∨ x = ((1, 1), (0, 1)) then 1 else 0,
    fun x => if x = ((0, 1), (1, 1)) then ⟨0, 1⟩
      else if x = ((1, 0), (0, 0)) then 1 else if x = ((1, 1), (0, 1)) then -1 else 0]

/-- Their weights. -/
def cv : Fin 6 → ℤ√2 := ![⟨4, -2⟩, ⟨4, -2⟩, ⟨4, -2⟩, ⟨4, -2⟩, ⟨-2, 2⟩, ⟨-2, 2⟩]

def RK (x y : Idx) : ℤ√2 := ∑ k, cv k * wv k x * wv k y

set_option maxRecDepth 100000 in
lemma key_decide : ∀ x y : Idx, LK (σ (x.1, y.2)) (σ (y.1, x.2)) = RK x y := by
  decide +kernel


/-- The PSD certificate for `Ω_H^Γ`. -/
def RHS : Op Idx := ∑ k : Fin 6, (toC (cv k) / 16) • ketbra (fun x => toC (wv k x))

lemma ptB_OmegaH : ptB OmegaH = RHS := by
  ext x y
  simp only [ptB, Matrix.of_apply, OmegaH_eq, key_decide, RHS, RK, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, ketbra, star_toC, map_sum, map_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma ketbra_psd {A : Type} [Fintype A] (v : A → ℂ) : (ketbra v).PosSemidef := by
  have : ketbra v = vecMulVec v (star v) := by ext x y; simp [ketbra, vecMulVec]
  rw [this]; exact posSemidef_vecMulVec_self_star v

lemma cv_nonneg (k : Fin 6) : (0 : ℂ) ≤ toC (cv k) / 16 := by
  rw [toC_real, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.zero_le_real]
  have h1 := one_lt_sqrt2
  have h2 := sqrt2_lt_two
  fin_cases k <;> simp [cv] <;> nlinarith

lemma RHS_psd : RHS.PosSemidef := by
  unfold RHS
  refine posSemidef_sum _ fun k _ => ?_
  exact (ketbra_psd _).smul (cv_nonneg k)

set_option maxRecDepth 100000 in
lemma ptr_decide : ∀ i j : Fin 2 × Fin 2,
    ∑ k : Fin 2 × Fin 2, LK (σ (i, k)) (σ (j, k)) = if i = j then 4 else 0 := by
  decide +kernel

lemma ptr_OmegaH :
    WildeQIT.partialTraceRight OmegaH = (1 / 4 : ℂ) • (1 : Op (Fin 2 × Fin 2)) := by
  ext i j
  simp only [WildeQIT.partialTraceRight, Matrix.of_apply, OmegaH_eq, ← Finset.sum_div,
    ← map_sum, ptr_decide, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [toC_apply] <;> norm_num


lemma cplx_nonneg (r : ℝ) (h : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := Complex.zero_le_real.mpr h

lemma half_nonneg' : (0 : ℂ) ≤ 1 / 2 := by
  have := cplx_nonneg (1 / 2) (by norm_num); push_cast at this; exact this

lemma four_nonneg' : (0 : ℂ) ≤ 4 := by
  have := cplx_nonneg 4 (by norm_num); push_cast at this; exact this

lemma shield_psd (j : Fin 4) : (shield j).PosSemidef := by
  fin_cases j
  · exact ((ketbra_psd _).add (ketbra_psd _)).smul half_nonneg'
  · exact ((ketbra_psd _).add (ketbra_psd _)).smul half_nonneg'
  · exact ketbra_psd _
  · exact ketbra_psd _

lemma OmegaHABAB_psd : OmegaHABAB.PosSemidef := by
  have hq1 : (0 : ℂ) ≤ ((qH / 2 : ℝ) : ℂ) := by
    rw [Complex.zero_le_real, qH]; linarith [sqrt2_lt_two]
  have hq2 : (0 : ℂ) ≤ (((1 - qH) / 2 : ℝ) : ℂ) := by
    rw [Complex.zero_le_real, qH]; linarith [one_lt_sqrt2]
  unfold OmegaHABAB
  refine (PosSemidef.add ?_ ?_).smul hq1 |>.add ((PosSemidef.add ?_ ?_).smul hq2) <;>
    exact (ketbra_psd _).kronecker (shield_psd _)

lemma OmegaH_psd : OmegaH.PosSemidef := by
  have : OmegaH = OmegaHABAB.submatrix σ σ := by ext x y; rfl
  rw [this]; exact OmegaHABAB_psd.submatrix σ

lemma choi_MH : choiMatrix MH = (4 : ℂ) • OmegaH := by
  ext x y
  simp [choiMatrix, MH, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

/-- Maps of the form `X ↦ Tr_A[(Xᵀ ⊗ 1) J]` with `J ⪰ 0` are completely positive. -/
lemma isCP_of_psd {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (J : Matrix (A × B) (A × B) ℂ) (hJ : J.PosSemidef) :
    IsCP (fun X : Op A => Matrix.of fun y y' => ∑ x, ∑ x', X x' x * J (x', y) (x, y')) := by
  intro r X hX
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hJ
  let K : Fin m → Matrix (Fin r × B) (Fin r × A) ℂ := fun i =>
    Matrix.of fun p q => if p.1 = q.1 then v i (q.2, p.2) else 0
  have hK : ∀ i (r1 : Fin r) (y : B) (q2 : Fin r × A),
      (K i * X) (r1, y) q2 = ∑ x', v i (x', y) * X (r1, x') q2 := by
    intro i r1 y q2
    simp only [Matrix.mul_apply, K, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single r1]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have hKK : ∀ i (r1 r2 : Fin r) (y y' : B),
      (K i * X * (K i)ᴴ) (r1, y) (r2, y') =
        ∑ x, (∑ x', v i (x', y) * X (r1, x') (r2, x)) * star (v i (x, y')) := by
    intro i r1 r2 y y'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [conjTranspose_apply, K, Matrix.of_apply, hK]
    rw [Finset.sum_eq_single r2]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [if_pos rfl]
    · intro b _ hb
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg (Ne.symm hb), star_zero, mul_zero]
    · simp
  have hsum : ampR (R := Fin r)
      (fun X : Op A => Matrix.of fun y y' => ∑ x, ∑ x', X x' x * J (x', y) (x, y')) X =
      ∑ i, K i * X * (K i)ᴴ := by
    ext ⟨r1, y⟩ ⟨r2, y'⟩
    simp only [ampR, Matrix.of_apply, Matrix.sum_apply, hKK, hv, vecMulVec_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  exact posSemidef_sum _ fun i _ => hX.mul_mul_conjTranspose_same (K i)

lemma MH_eq : MH = fun X : Op (Fin 2 × Fin 2) =>
    Matrix.of fun y y' => ∑ x, ∑ x', X x' x * ((4 : ℂ) • OmegaH) (x', y) (x, y') := by
  funext X; ext y y'; simp [MH]

lemma MH_isCP : IsCP MH := by
  rw [MH_eq]
  exact isCP_of_psd _ (OmegaH_psd.smul four_nonneg')

lemma MH_isCLinear : IsCLinear MH := by
  constructor
  · intro X Y
    ext y y'
    simp only [MH, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  · intro c X
    ext y y'
    simp only [MH, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma MH_isTP : IsTP MH := by
  intro X
  have hptr := ptr_OmegaH
  have h : ∀ x x' : Fin 2 × Fin 2, ∑ y, OmegaH (x', y) (x, y) = if x' = x then 1 / 4 else 0 := by
    intro x x'
    have := congrFun (congrFun hptr x') x
    simp only [WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at this
    rw [this]; split_ifs <;> simp
  simp only [Matrix.trace, Matrix.diag, MH, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single x]
  · rw [h, if_pos rfl]; ring
  · intro x' _ hx'
    rw [h, if_neg hx']; ring
  · simp

lemma ptB_smul (c : ℂ) (M : Op ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) :
    ptB (c • M) = c • ptB M := by
  ext x y; rfl

end S22aux

open S22aux in
/-- **Proposition S22** (PPT and trace-preserving Choi conditions; arXiv:2607.24693v3, p. S26). The
state `Ω_H` satisfies `Ω_H ⪰ 0`, `Ω_H^{Γ_{BB'}} ⪰ 0`, `Tr_{BB'} Ω_H = (1/4) 1_{AA'}` (S147) (bipartition
`AA' : BB'`). Consequently `J_H = 4Ω_H` is the unnormalized Choi matrix of the trace-preserving PPT
channel `M_H : AA' → BB'` of Eq. (S153). -/
theorem solution :
    OmegaH.PosSemidef ∧ (ptB OmegaH).PosSemidef ∧
    WildeQIT.partialTraceRight OmegaH = (1 / 4 : ℂ) • (1 : Op (Fin 2 × Fin 2)) ∧
    choiMatrix MH = (4 : ℂ) • OmegaH ∧ IsPPTChannel MH := by
  refine ⟨OmegaH_psd, ?_, ptr_OmegaH, choi_MH, ⟨MH_isCLinear, MH_isCP, MH_isTP⟩, ?_⟩
  · rw [ptB_OmegaH]; exact RHS_psd
  · rw [choi_MH, ptB_smul, ptB_OmegaH]
    exact RHS_psd.smul four_nonneg'
