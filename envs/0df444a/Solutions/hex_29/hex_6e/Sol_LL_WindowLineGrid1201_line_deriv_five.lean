-- Prove2me | solution 1 for LL_WindowLineGrid1201.line_deriv_five
-- status  : ACCEPTED   (prove)
-- author  : @go6602
-- created : 2026-12-04T15:41:30.331955+00:00
-- url     : https://prove2.me/submissions/ee6b5963-21d6-46e4-baf9-f7d0b8024fe5

import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 16000000

namespace LineDerivFiveEngine

/-! ### Section 1: Dyadic Interval Arithmetic at Scale `D = 2^20` -/

abbrev D : ℕ := 1048576

lemma D_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D]

def floorDiv (a : ℤ) (b : ℕ) : ℤ := a / (b : ℤ)
def ceilDiv (a : ℤ) (b : ℕ) : ℤ := -((-a) / (b : ℤ))

lemma floorDiv_le_div (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (floorDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have h1 : (b : ℤ) * (a / (b : ℤ)) + a % (b : ℤ) = a := Int.mul_ediv_add_emod a (b : ℤ)
  have h2 : 0 ≤ a % (b : ℤ) := Int.emod_nonneg a (by exact_mod_cast (ne_of_gt hb))
  have h3 : (a / (b : ℤ)) * (b : ℤ) ≤ a := by linarith
  have h4 : ((a / (b : ℤ) : ℤ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h3
  exact h4

lemma div_le_ceilDiv (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have h := floorDiv_le_div (-a) hb
  unfold ceilDiv floorDiv at *
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

structure Iv where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

def Iv.Mem (I : Iv) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (D : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (D : ℝ)

def Iv.pt (n : ℤ) : Iv := ⟨n, n⟩
def Iv.zero : Iv := ⟨0, 0⟩
def Iv.one : Iv := ⟨D, D⟩

def Iv.add (A B : Iv) : Iv := ⟨A.lo + B.lo, A.hi + B.hi⟩
def Iv.sub (A B : Iv) : Iv := ⟨A.lo - B.hi, A.hi - B.lo⟩
def Iv.neg (A : Iv) : Iv := ⟨-A.hi, -A.lo⟩
def Iv.widen (A : Iv) (e : ℤ) : Iv := ⟨A.lo - e, A.hi + e⟩

def Iv.mulInt (A : Iv) (k : ℤ) : Iv :=
  if 0 ≤ k then ⟨k * A.lo, k * A.hi⟩ else ⟨k * A.hi, k * A.lo⟩

def Iv.divNat (A : Iv) (m : ℕ) : Iv :=
  ⟨floorDiv A.lo m, ceilDiv A.hi m⟩

def Iv.mul (A B : Iv) : Iv :=
  let p1 := A.lo * B.lo
  let p2 := A.lo * B.hi
  let p3 := A.hi * B.lo
  let p4 := A.hi * B.hi
  ⟨floorDiv (min (min p1 p2) (min p3 p4)) D,
   ceilDiv (max (max p1 p2) (max p3 p4)) D⟩

def Iv.maxAbs (A : Iv) : ℤ := max (max A.hi (-A.lo)) (max (-A.hi) A.lo)

def forceIv {α : Type} (I : Iv) (k : Iv → α) : α :=
  match I with
  | ⟨lo, hi⟩ => k ⟨lo, hi⟩

lemma forceIv_eq {α : Type} (I : Iv) (k : Iv → α) : forceIv I k = k I := by
  cases I; rfl

lemma Iv.pt_mem (n : ℤ) : (Iv.pt n).Mem ((n : ℝ) / (D : ℝ)) := ⟨le_rfl, le_rfl⟩

lemma Iv.zero_mem : Iv.zero.Mem 0 := by
  constructor <;> simp [Iv.zero]

lemma Iv.one_mem : Iv.one.Mem 1 := by
  constructor <;> simp [Iv.one]

lemma Iv.Mem.add_mem {A B : Iv} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (A.add B).Mem (x + y) := by
  constructor <;> (unfold Iv.add; push_cast; rw [add_div]; linarith [hx.1, hx.2, hy.1, hy.2])

lemma Iv.Mem.sub_mem {A B : Iv} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (A.sub B).Mem (x - y) := by
  constructor <;> (unfold Iv.sub; push_cast; rw [sub_div]; linarith [hx.1, hx.2, hy.1, hy.2])

lemma Iv.Mem.neg_mem {A : Iv} {x : ℝ} (hx : A.Mem x) :
    A.neg.Mem (-x) := by
  constructor <;> (unfold Iv.neg; push_cast; rw [neg_div]; linarith [hx.1, hx.2])

lemma Iv.Mem.widen_mem {A : Iv} {x y : ℝ} {e : ℤ} (hx : A.Mem x)
    (hxy : |y - x| ≤ (e : ℝ) / (D : ℝ)) :
    (A.widen e).Mem y := by
  have h := abs_le.mp hxy
  constructor
  · unfold Iv.widen; simp only [Int.cast_sub]; rw [sub_div]; linarith [hx.1, h.1]
  · unfold Iv.widen; simp only [Int.cast_add]; rw [add_div]; linarith [hx.2, h.2]

lemma Iv.Mem.mulInt_mem {A : Iv} {x : ℝ} (hx : A.Mem x) (k : ℤ) :
    (A.mulInt k).Mem ((k : ℝ) * x) := by
  unfold Iv.mulInt
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    constructor
    · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx.1 hkR
    · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx.2 hkR
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    constructor
    · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hx.2 hkR
    · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hx.1 hkR

lemma Iv.Mem.divNat_mem {A : Iv} {x : ℝ} (hx : A.Mem x) {m : ℕ} (hm : 0 < m) :
    (A.divNat m).Mem (x / (m : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  constructor
  · have hfl := floorDiv_le_div A.lo hm
    have hdiv := div_le_div_of_nonneg_right hfl hD.le
    rw [div_right_comm] at hdiv
    exact le_trans hdiv (div_le_div_of_nonneg_right hx.1 hmR.le)
  · have hcl := div_le_ceilDiv A.hi hm
    have hdiv := div_le_div_of_nonneg_right hcl hD.le
    rw [div_right_comm] at hdiv
    exact le_trans (div_le_div_of_nonneg_right hx.2 hmR.le) hdiv

lemma Iv.Mem.abs_le_maxAbs {A : Iv} {x : ℝ} (hx : A.Mem x) :
    |x| ≤ (A.maxAbs : ℝ) / (D : ℝ) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  rw [abs_le]
  have h1 : A.hi ≤ A.maxAbs := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : -A.lo ≤ A.maxAbs := le_trans (le_max_right _ _) (le_max_left _ _)
  have h1R : (A.hi : ℝ) ≤ (A.maxAbs : ℝ) := by exact_mod_cast h1
  have h2R : -(A.lo : ℝ) ≤ (A.maxAbs : ℝ) := by exact_mod_cast h2
  constructor
  · have : -(A.maxAbs : ℝ) / (D : ℝ) ≤ (A.lo : ℝ) / (D : ℝ) := by
      rw [div_le_div_iff_of_pos_right hD]; linarith
    linarith [hx.1]
  · have : (A.hi : ℝ) / (D : ℝ) ≤ (A.maxAbs : ℝ) / (D : ℝ) :=
      div_le_div_of_nonneg_right h1R hD.le
    linarith [hx.2]

lemma prod_between_corners {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  constructor
  · by_cases hy : 0 ≤ y
    · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy
      by_cases ha : 0 ≤ a
      · exact le_trans (le_trans (min_le_of_left_le (min_le_left _ _)) (mul_le_mul_of_nonneg_left hy1 ha)) h1
      · exact le_trans (le_trans (min_le_of_left_le (min_le_right _ _)) (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha))) h1
    · have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hy)
      by_cases hb : 0 ≤ b
      · exact le_trans (le_trans (min_le_of_right_le (min_le_left _ _)) (mul_le_mul_of_nonneg_left hy1 hb)) h1
      · exact le_trans (le_trans (min_le_of_right_le (min_le_right _ _)) (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hb))) h1
  · by_cases hy : 0 ≤ y
    · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hx2 hy
      by_cases hb : 0 ≤ b
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hy2 hb) (le_max_of_le_right (le_max_right _ _)))
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hb)) (le_max_of_le_right (le_max_left _ _)))
    · have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hy)
      by_cases ha : 0 ≤ a
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hy2 ha) (le_max_of_le_left (le_max_right _ _)))
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha)) (le_max_of_le_left (le_max_left _ _)))

lemma Iv.Mem.mul_mem {A B : Iv} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (A.mul B).Mem (x * y) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hD2 : (0 : ℝ) < (D : ℝ) * (D : ℝ) := mul_pos hD hD
  have hbc := prod_between_corners hx.1 hx.2 hy.1 hy.2
  have hDnat : 0 < D := by norm_num [D]
  have hmin_div : ∀ u v : ℝ, min u v / ((D : ℝ) * (D : ℝ)) =
      min (u / ((D : ℝ) * (D : ℝ))) (v / ((D : ℝ) * (D : ℝ))) := fun u v => by
    rcases le_total u v with h | h
    · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hD2.le)]
    · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hD2.le)]
  have hmax_div : ∀ u v : ℝ, max u v / ((D : ℝ) * (D : ℝ)) =
      max (u / ((D : ℝ) * (D : ℝ))) (v / ((D : ℝ) * (D : ℝ))) := fun u v => by
    rcases le_total u v with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hD2.le)]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hD2.le)]
  constructor
  · have hfl := floorDiv_le_div (min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))) hDnat
    have hdiv := div_le_div_of_nonneg_right hfl hD.le
    have hcast : ((min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi)) : ℤ) : ℝ) / (D : ℝ) / (D : ℝ) =
        min (min (((A.lo : ℝ) / (D : ℝ)) * ((B.lo : ℝ) / (D : ℝ))) (((A.lo : ℝ) / (D : ℝ)) * ((B.hi : ℝ) / (D : ℝ))))
            (min (((A.hi : ℝ) / (D : ℝ)) * ((B.lo : ℝ) / (D : ℝ))) (((A.hi : ℝ) / (D : ℝ)) * ((B.hi : ℝ) / (D : ℝ)))) := by
      simp only [Int.cast_min, Int.cast_mul]
      rw [div_div, hmin_div, hmin_div, hmin_div]
      simp only [mul_div_mul_comm]
    unfold Iv.mul; dsimp only; linarith [hbc.1]
  · have hcl := div_le_ceilDiv (max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))) hDnat
    have hdiv := div_le_div_of_nonneg_right hcl hD.le
    have hcast : ((max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi)) : ℤ) : ℝ) / (D : ℝ) / (D : ℝ) =
        max (max (((A.lo : ℝ) / (D : ℝ)) * ((B.lo : ℝ) / (D : ℝ))) (((A.lo : ℝ) / (D : ℝ)) * ((B.hi : ℝ) / (D : ℝ))))
            (max (((A.hi : ℝ) / (D : ℝ)) * ((B.lo : ℝ) / (D : ℝ))) (((A.hi : ℝ) / (D : ℝ)) * ((B.hi : ℝ) / (D : ℝ)))) := by
      simp only [Int.cast_max, Int.cast_mul]
      rw [div_div, hmax_div, hmax_div, hmax_div]
      simp only [mul_div_mul_comm]
    unfold Iv.mul; dsimp only; linarith [hbc.2]

/-! ### Section 1B: Certified `exp`, Prime Logs, `1/√n`, and `cos`/`sin` -/

def realExpSmall7 (x : Iv) : Iv :=
  let t6 := Iv.one.add ((x.mul Iv.one).divNat 7)
  let t5 := Iv.one.add ((x.mul t6).divNat 6)
  let t4 := Iv.one.add ((x.mul t5).divNat 5)
  let t3 := Iv.one.add ((x.mul t4).divNat 4)
  let t2 := Iv.one.add ((x.mul t3).divNat 3)
  let t1 := Iv.one.add ((x.mul t2).divNat 2)
  let t0 := Iv.one.add (x.mul t1)
  t0.widen 1

lemma realExpSmall7_mem {I : Iv} {x : ℝ} (hI : I.Mem x) (hx : |x| ≤ 1 / 4) :
    (realExpSmall7 I).Mem (Real.exp x) := by
  have hx1 : |x| ≤ 1 := by linarith
  have hb := Real.exp_bound hx1 (n := 8) (by norm_num)
  have hpow : |x| ^ 8 ≤ (1 / 4 : ℝ) ^ 8 := pow_le_pow_left₀ (abs_nonneg x) hx 8
  have hnum : (1 / 4 : ℝ) ^ 8 * ((Nat.succ 8 : ℝ) * ((Nat.factorial 8 : ℝ) * 8)⁻¹) ≤ (1 : ℝ) / (D : ℝ) := by
    norm_num [Nat.factorial, D]
  have hpos : (0 : ℝ) ≤ (Nat.succ 8 : ℝ) * ((Nat.factorial 8 : ℝ) * 8)⁻¹ := by positivity
  have herr : |Real.exp x - ∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)| ≤ (1 : ℝ) / (D : ℝ) :=
    le_trans hb (le_trans (mul_le_mul_of_nonneg_right hpow hpos) hnum)
  have hhorner : ∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ) =
      1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * 1 / 7) / 6) / 5) / 4) / 3) / 2) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num; ring
  have h6 := Iv.one_mem.add_mem ((hI.mul_mem Iv.one_mem).divNat_mem (by norm_num : 0 < 7))
  have h5 := Iv.one_mem.add_mem ((hI.mul_mem h6).divNat_mem (by norm_num : 0 < 6))
  have h4 := Iv.one_mem.add_mem ((hI.mul_mem h5).divNat_mem (by norm_num : 0 < 5))
  have h3 := Iv.one_mem.add_mem ((hI.mul_mem h4).divNat_mem (by norm_num : 0 < 4))
  have h2 := Iv.one_mem.add_mem ((hI.mul_mem h3).divNat_mem (by norm_num : 0 < 3))
  have h1 := Iv.one_mem.add_mem ((hI.mul_mem h2).divNat_mem (by norm_num : 0 < 2))
  have h0 := Iv.one_mem.add_mem (hI.mul_mem h1)
  unfold realExpSmall7
  refine h0.widen_mem ?_
  simp only [Nat.cast_ofNat]
  rw [← hhorner]
  simpa using herr

def realExpDiv16 (x : Iv) : Iv :=
  let y0 := realExpSmall7 (x.divNat 16)
  let y1 := y0.mul y0
  let y2 := y1.mul y1
  let y3 := y2.mul y2
  y3.mul y3

lemma realExpDiv16_mem {I : Iv} {x : ℝ} (hI : I.Mem x) (hx : |x| ≤ 4) :
    (realExpDiv16 I).Mem (Real.exp x) := by
  have hx16 : |x / 16| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
  have h0 := realExpSmall7_mem (hI.divNat_mem (by norm_num : 0 < 16)) hx16
  have h1 := h0.mul_mem h0
  have h2 := h1.mul_mem h1
  have h3 := h2.mul_mem h2
  have h4 := h3.mul_mem h3
  have hexp : (((Real.exp (x / 16) * Real.exp (x / 16)) * (Real.exp (x / 16) * Real.exp (x / 16))) *
      ((Real.exp (x / 16) * Real.exp (x / 16)) * (Real.exp (x / 16) * Real.exp (x / 16)))) *
      (((Real.exp (x / 16) * Real.exp (x / 16)) * (Real.exp (x / 16) * Real.exp (x / 16))) *
      ((Real.exp (x / 16) * Real.exp (x / 16)) * (Real.exp (x / 16) * Real.exp (x / 16)))) = Real.exp x := by
    simp only [← Real.exp_add]
    congr 1; ring
  have h16cast : ((16 : ℕ) : ℝ) = (16 : ℝ) := by norm_num
  rw [h16cast] at h4
  exact hexp ▸ h4

def primeList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

def primeLogIv : ℕ → Iv
  | 2  => ⟨726768, 726848⟩
  | 3  => ⟨1151936, 1152016⟩
  | 5  => ⟨1687584, 1687648⟩
  | 7  => ⟨2040400, 2040464⟩
  | 11 => ⟨2514336, 2514416⟩
  | 13 => ⟨2689504, 2689584⟩
  | 17 => ⟨2970800, 2970864⟩
  | 19 => ⟨3087440, 3087504⟩
  | 23 => ⟨3287776, 3287824⟩
  | _  => Iv.zero

def checkPrimeLogs : Bool :=
  primeList.all fun p =>
    let I := primeLogIv p
    decide (0 ≤ I.lo ∧ I.lo ≤ I.hi ∧ I.hi ≤ 4 * (D : ℤ) ∧
      (realExpDiv16 (Iv.pt I.lo)).hi ≤ (p : ℤ) * (D : ℤ) ∧
      (p : ℤ) * (D : ℤ) ≤ (realExpDiv16 (Iv.pt I.hi)).lo)

lemma checkPrimeLogs_ok : checkPrimeLogs = true := by decide +kernel

lemma primeLogIv_mem {p : ℕ} (hp : p ∈ primeList) :
    (primeLogIv p).Mem (Real.log (p : ℝ)) := by
  have hall := List.all_eq_true.mp checkPrimeLogs_ok p hp
  simp only [decide_eq_true_eq] at hall
  rcases hall with ⟨hlo_nn, hlohi, hhi4, heLo, heHi⟩
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := by simp [primeList] at hp; omega
    exact_mod_cast this
  have hlo_abs : |((primeLogIv p).lo : ℝ) / (D : ℝ)| ≤ 4 := by
    rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hlo_nn) hD.le), div_le_iff₀ hD]
    have hle : (primeLogIv p).lo ≤ 4 * (D : ℤ) := le_trans hlohi hhi4
    have hcast : ((primeLogIv p).lo : ℝ) ≤ ((4 * (D : ℤ) : ℤ) : ℝ) := by exact_mod_cast hle
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hcast; linarith
  have hhi_abs : |((primeLogIv p).hi : ℝ) / (D : ℝ)| ≤ 4 := by
    rw [abs_of_nonneg (div_nonneg (by exact_mod_cast (le_trans hlo_nn hlohi)) hD.le), div_le_iff₀ hD]
    have hcast : ((primeLogIv p).hi : ℝ) ≤ ((4 * (D : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi4
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hcast; linarith
  have h1 := (realExpDiv16_mem (Iv.pt_mem (primeLogIv p).lo) hlo_abs).2
  have h2 := (realExpDiv16_mem (Iv.pt_mem (primeLogIv p).hi) hhi_abs).1
  have heLoR : ((realExpDiv16 (Iv.pt (primeLogIv p).lo)).hi : ℝ) / (D : ℝ) ≤ (p : ℝ) := by
    rw [div_le_iff₀ hD]
    have hcast : ((realExpDiv16 (Iv.pt (primeLogIv p).lo)).hi : ℝ) ≤ (((p : ℤ) * (D : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast heLo
    simp only [Int.cast_mul, Int.cast_natCast] at hcast; linarith
  have heHiR : (p : ℝ) ≤ ((realExpDiv16 (Iv.pt (primeLogIv p).hi)).lo : ℝ) / (D : ℝ) := by
    rw [le_div_iff₀ hD]
    have hcast : (((p : ℤ) * (D : ℤ) : ℤ) : ℝ) ≤ ((realExpDiv16 (Iv.pt (primeLogIv p).hi)).lo : ℝ) := by
      exact_mod_cast heHi
    simp only [Int.cast_mul, Int.cast_natCast] at hcast; linarith
  constructor
  · rw [← Real.exp_le_exp, Real.exp_log hp_pos]; linarith
  · rw [← Real.exp_le_exp, Real.exp_log hp_pos]; linarith

def logIv25 : ℕ → Iv
  | 1  => Iv.zero
  | 2  => primeLogIv 2
  | 3  => primeLogIv 3
  | 4  => (primeLogIv 2).mulInt 2
  | 5  => primeLogIv 5
  | 6  => (primeLogIv 2).add (primeLogIv 3)
  | 7  => primeLogIv 7
  | 8  => (primeLogIv 2).mulInt 3
  | 9  => (primeLogIv 3).mulInt 2
  | 10 => (primeLogIv 2).add (primeLogIv 5)
  | 11 => primeLogIv 11
  | 12 => ((primeLogIv 2).mulInt 2).add (primeLogIv 3)
  | 13 => primeLogIv 13
  | 14 => (primeLogIv 2).add (primeLogIv 7)
  | 15 => (primeLogIv 3).add (primeLogIv 5)
  | 16 => (primeLogIv 2).mulInt 4
  | 17 => primeLogIv 17
  | 18 => (primeLogIv 2).add ((primeLogIv 3).mulInt 2)
  | 19 => primeLogIv 19
  | 20 => ((primeLogIv 2).mulInt 2).add (primeLogIv 5)
  | 21 => (primeLogIv 3).add (primeLogIv 7)
  | 22 => (primeLogIv 2).add (primeLogIv 11)
  | 23 => primeLogIv 23
  | 24 => ((primeLogIv 2).mulInt 3).add (primeLogIv 3)
  | 25 => (primeLogIv 5).mulInt 2
  | _  => Iv.zero

lemma logIv25_mem {n : ℕ} (hn1 : 1 ≤ n) (hn25 : n ≤ 25) :
    (logIv25 n).Mem (Real.log (n : ℝ)) := by
  have h2 := primeLogIv_mem (p := 2) (by decide)
  have h3 := primeLogIv_mem (p := 3) (by decide)
  have h5 := primeLogIv_mem (p := 5) (by decide)
  have h7 := primeLogIv_mem (p := 7) (by decide)
  have h11 := primeLogIv_mem (p := 11) (by decide)
  have h13 := primeLogIv_mem (p := 13) (by decide)
  have h17 := primeLogIv_mem (p := 17) (by decide)
  have h19 := primeLogIv_mem (p := 19) (by decide)
  have h23 := primeLogIv_mem (p := 23) (by decide)
  simp only [Nat.cast_ofNat] at h2 h3 h5 h7 h11 h13 h17 h19 h23
  have hmul : ∀ a b : ℕ, 0 < a → 0 < b → Real.log ((a * b : ℕ) : ℝ) = Real.log (a : ℝ) + Real.log (b : ℝ) := by
    intro a b ha hb
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (ne_of_gt ha)) (by exact_mod_cast (ne_of_gt hb))]
  interval_cases n
  · simpa [logIv25] using Iv.zero_mem
  · simpa [logIv25] using h2
  · simpa [logIv25] using h3
  · have h : Real.log (4 : ℝ) = (2 : ℤ) * Real.log 2 := by
      have := hmul 2 2 (by norm_num) (by norm_num); norm_num at this; push_cast; linarith
    simpa [logIv25, h] using h2.mulInt_mem 2
  · simpa [logIv25] using h5
  · have h : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      have := hmul 2 3 (by norm_num) (by norm_num); norm_num at this; exact this
    simpa [logIv25, h] using h2.add_mem h3
  · simpa [logIv25] using h7
  · have h : Real.log (8 : ℝ) = (3 : ℤ) * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
    simpa [logIv25, h] using h2.mulInt_mem 3
  · have h : Real.log (9 : ℝ) = (2 : ℤ) * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
    simpa [logIv25, h] using h3.mulInt_mem 2
  · have h : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
      have := hmul 2 5 (by norm_num) (by norm_num); norm_num at this; exact this
    simpa [logIv25, h] using h2.add_mem h5
  · simpa [logIv25] using h11
  · have h : Real.log (12 : ℝ) = (2 : ℤ) * Real.log 2 + Real.log 3 := by
      have := hmul 4 3 (by norm_num) (by norm_num)
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
      norm_num at this; push_cast; linarith
    simpa [logIv25, h] using (h2.mulInt_mem 2).add_mem h3
  · simpa [logIv25] using h13
  · have h : Real.log (14 : ℝ) = Real.log 2 + Real.log 7 := by
      have := hmul 2 7 (by norm_num) (by norm_num); norm_num at this; exact this
    simpa [logIv25, h] using h2.add_mem h7
  · have h : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
      have := hmul 3 5 (by norm_num) (by norm_num); norm_num at this; exact this
    simpa [logIv25, h] using h3.add_mem h5
  · have h : Real.log (16 : ℝ) = (4 : ℤ) * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
    simpa [logIv25, h] using h2.mulInt_mem 4
  · simpa [logIv25] using h17
  · have h : Real.log (18 : ℝ) = Real.log 2 + (2 : ℤ) * Real.log 3 := by
      have := hmul 2 9 (by norm_num) (by norm_num)
      have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
      norm_num at this; push_cast; linarith
    simpa [logIv25, h] using h2.add_mem (h3.mulInt_mem 2)
  · simpa [logIv25] using h19
  · have h : Real.log (20 : ℝ) = (2 : ℤ) * Real.log 2 + Real.log 5 := by
      have := hmul 4 5 (by norm_num) (by norm_num)
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
      norm_num at this; push_cast; linarith
    simpa [logIv25, h] using (h2.mulInt_mem 2).add_mem h5
  · have h : Real.log (21 : ℝ) = Real.log 3 + Real.log 7 := by
      have := hmul 3 7 (by norm_num) (by norm_num); norm_num at this; exact this
    simpa [logIv25, h] using h3.add_mem h7
  · have h : Real.log (22 : ℝ) = Real.log 2 + Real.log 11 := by
      have := hmul 2 11 (by norm_num) (by norm_num); norm_num at this; exact this
    simpa [logIv25, h] using h2.add_mem h11
  · simpa [logIv25] using h23
  · have h : Real.log (24 : ℝ) = (3 : ℤ) * Real.log 2 + Real.log 3 := by
      have := hmul 8 3 (by norm_num) (by norm_num)
      have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
      norm_num at this; push_cast; linarith
    simpa [logIv25, h] using (h2.mulInt_mem 3).add_mem h3
  · have h : Real.log (25 : ℝ) = (2 : ℤ) * Real.log 5 := by
      rw [show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
    simpa [logIv25, h] using h5.mulInt_mem 2

lemma log5_le : Real.log (5 : ℝ) ≤ 161 / 100 := by
  have h := (primeLogIv_mem (p := 5) (by decide)).2
  have h5 : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
  rw [h5] at h
  have hnum : ((primeLogIv 5).hi : ℝ) / (D : ℝ) ≤ 161 / 100 := by norm_num [primeLogIv, D]
  linarith

def invSqrtIv25 : ℕ → Iv
  | 1  => ⟨1048576, 1048576⟩
  | 2  => ⟨741455, 741456⟩
  | 3  => ⟨605395, 605396⟩
  | 4  => ⟨524288, 524288⟩
  | 5  => ⟨468937, 468938⟩
  | 6  => ⟨428079, 428080⟩
  | 7  => ⟨396324, 396325⟩
  | 8  => ⟨370727, 370728⟩
  | 9  => ⟨349525, 349526⟩
  | 10 => ⟨331588, 331589⟩
  | 11 => ⟨316157, 316158⟩
  | 12 => ⟨302697, 302698⟩
  | 13 => ⟨290822, 290823⟩
  | 14 => ⟨280243, 280244⟩
  | 15 => ⟨270741, 270742⟩
  | 16 => ⟨262144, 262144⟩
  | 17 => ⟨254317, 254318⟩
  | 18 => ⟨247151, 247152⟩
  | 19 => ⟨240559, 240560⟩
  | 20 => ⟨234468, 234469⟩
  | 21 => ⟨228818, 228819⟩
  | 22 => ⟨223557, 223558⟩
  | 23 => ⟨218643, 218644⟩
  | 24 => ⟨214039, 214040⟩
  | 25 => ⟨209715, 209716⟩
  | _  => Iv.zero

def checkInvSqrt25 : Bool :=
  (List.range 25).all fun j =>
    let n := j + 1
    let I := invSqrtIv25 n
    decide (0 ≤ I.lo ∧ I.lo ≤ I.hi ∧
      (n : ℤ) * I.lo * I.lo ≤ (D : ℤ) * (D : ℤ) ∧
      (D : ℤ) * (D : ℤ) ≤ (n : ℤ) * I.hi * I.hi)

lemma checkInvSqrt25_ok : checkInvSqrt25 = true := by decide +kernel

lemma invSqrtIv25_mem {n : ℕ} (hn1 : 1 ≤ n) (hn25 : n ≤ 25) :
    (invSqrtIv25 n).Mem ((Real.sqrt (n : ℝ))⁻¹) := by
  have hj : n - 1 ∈ List.range 25 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp checkInvSqrt25_ok (n - 1) hj
  simp only [decide_eq_true_eq] at hall
  have hne : n - 1 + 1 = n := by omega
  rw [hne] at hall
  rcases hall with ⟨hlo_nn, hlohi, hsq1, hsq2⟩
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_inv_sq : ((Real.sqrt (n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hn_pos.le]
  have hloR : (0 : ℝ) ≤ ((invSqrtIv25 n).lo : ℝ) / (D : ℝ) :=
    div_nonneg (by exact_mod_cast hlo_nn) hD.le
  have hhiR : (0 : ℝ) ≤ ((invSqrtIv25 n).hi : ℝ) / (D : ℝ) :=
    div_nonneg (by exact_mod_cast (le_trans hlo_nn hlohi)) hD.le
  have hsq1R : ((invSqrtIv25 n).lo : ℝ) / (D : ℝ) * (((invSqrtIv25 n).lo : ℝ) / (D : ℝ)) ≤ (n : ℝ)⁻¹ := by
    have h1 : (n : ℝ) * (((invSqrtIv25 n).lo : ℝ) * ((invSqrtIv25 n).lo : ℝ)) ≤ (D : ℝ) * (D : ℝ) := by
      have hcast : (((n : ℤ) * (invSqrtIv25 n).lo * (invSqrtIv25 n).lo : ℤ) : ℝ) ≤ (((D : ℤ) * (D : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hsq1
      simp only [Int.cast_mul, Int.cast_natCast] at hcast
      rw [mul_assoc] at hcast; exact hcast
    rw [← one_div, le_div_iff₀ hn_pos]
    calc ((invSqrtIv25 n).lo : ℝ) / (D : ℝ) * (((invSqrtIv25 n).lo : ℝ) / (D : ℝ)) * (n : ℝ)
        = (n : ℝ) * (((invSqrtIv25 n).lo : ℝ) * ((invSqrtIv25 n).lo : ℝ)) / ((D : ℝ) * (D : ℝ)) := by ring
      _ ≤ ((D : ℝ) * (D : ℝ)) / ((D : ℝ) * (D : ℝ)) := div_le_div_of_nonneg_right h1 (mul_pos hD hD).le
      _ = 1 := div_self (ne_of_gt (mul_pos hD hD))
  have hsq2R : (n : ℝ)⁻¹ ≤ ((invSqrtIv25 n).hi : ℝ) / (D : ℝ) * (((invSqrtIv25 n).hi : ℝ) / (D : ℝ)) := by
    have h1 : (D : ℝ) * (D : ℝ) ≤ (n : ℝ) * (((invSqrtIv25 n).hi : ℝ) * ((invSqrtIv25 n).hi : ℝ)) := by
      have hcast : (((D : ℤ) * (D : ℤ) : ℤ) : ℝ) ≤ (((n : ℤ) * (invSqrtIv25 n).hi * (invSqrtIv25 n).hi : ℤ) : ℝ) := by
        exact_mod_cast hsq2
      simp only [Int.cast_mul, Int.cast_natCast] at hcast
      rw [mul_assoc] at hcast; exact hcast
    rw [inv_le_iff_one_le_mul₀ hn_pos]
    calc (1 : ℝ) = ((D : ℝ) * (D : ℝ)) / ((D : ℝ) * (D : ℝ)) := (div_self (ne_of_gt (mul_pos hD hD))).symm
      _ ≤ (n : ℝ) * (((invSqrtIv25 n).hi : ℝ) * ((invSqrtIv25 n).hi : ℝ)) / ((D : ℝ) * (D : ℝ)) :=
          div_le_div_of_nonneg_right h1 (mul_pos hD hD).le
      _ = ((invSqrtIv25 n).hi : ℝ) / (D : ℝ) * (((invSqrtIv25 n).hi : ℝ) / (D : ℝ)) * (n : ℝ) := by ring
  constructor
  · nlinarith [hsq_inv_sq, inv_pos.mpr hsq_pos]
  · nlinarith [hsq_inv_sq, inv_pos.mpr hsq_pos]

def twoPiIv : Iv := ⟨6588397, 6588398⟩

lemma twoPiIv_mem : twoPiIv.Mem (2 * Real.pi) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  constructor <;> (unfold twoPiIv; norm_num [D]; linarith)

def cosSinSmall7 (x : Iv) : Iv × Iv :=
  let x2 := x.mul x
  let x4 := x2.mul x2
  let x6 := x4.mul x2
  let c := (((Iv.one.sub (x2.divNat 2)).add (x4.divNat 24)).sub (x6.divNat 720)).widen 1
  let s := (x.mul (((Iv.one.sub (x2.divNat 6)).add (x4.divNat 120)).sub (x6.divNat 5040))).widen 1
  (c, s)

lemma cosSinSmall7_mem {I : Iv} {x : ℝ} (hI : I.Mem x) (hx : |x| ≤ 1 / 2) :
    (cosSinSmall7 I).1.Mem (Real.cos x) ∧ (cosSinSmall7 I).2.Mem (Real.sin x) := by
  set z : ℂ := (x : ℂ) * Complex.I
  have hzn : ‖z‖ = |x| := by
    simp [z, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
  have hz1 : ‖z‖ ≤ 1 := by rw [hzn]; linarith
  have hb := Complex.exp_bound hz1 (n := 8) (by norm_num)
  have hpow : ‖z‖ ^ 8 ≤ (1 / 2 : ℝ) ^ 8 := by
    rw [hzn]; exact pow_le_pow_left₀ (abs_nonneg x) hx 8
  have hnum : (1 / 2 : ℝ) ^ 8 * ((Nat.succ 8 : ℝ) * ((Nat.factorial 8 : ℝ) * 8)⁻¹) ≤ (1 : ℝ) / (D : ℝ) := by
    norm_num [Nat.factorial, D]
  have hpos : (0 : ℝ) ≤ (Nat.succ 8 : ℝ) * ((Nat.factorial 8 : ℝ) * 8)⁻¹ := by positivity
  have htot : ‖Complex.exp z - ∑ m ∈ Finset.range 8, z ^ m / (m.factorial : ℂ)‖ ≤ (1 : ℝ) / (D : ℝ) :=
    le_trans hb (le_trans (mul_le_mul_of_nonneg_right hpow hpos) hnum)
  have hexp_eq : Complex.exp z = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    dsimp only [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_re : (Complex.exp z).re = Real.cos x := by
    rw [hexp_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have hexp_im : (Complex.exp z).im = Real.sin x := by
    rw [hexp_eq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring
  have hsum_val : ∑ m ∈ Finset.range 8, z ^ m / (m.factorial : ℂ) =
      ((1 - x * x / 2 + (x * x) * (x * x) / 24 - (x * x) * (x * x) * (x * x) / 720 : ℝ) : ℂ) +
      ((x * (1 - x * x / 6 + (x * x) * (x * x) / 120 - (x * x) * (x * x) * (x * x) / 5040) : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, z, pow_succ, pow_zero]
    apply Complex.ext <;> (simp; ring)
  have hre_err : |Real.cos x - (1 - x * x / 2 + (x * x) * (x * x) / 24 - (x * x) * (x * x) * (x * x) / 720)| ≤
      (1 : ℝ) / (D : ℝ) := by
    have h1 := le_trans (Complex.abs_re_le_norm (Complex.exp z - ∑ m ∈ Finset.range 8, z ^ m / (m.factorial : ℂ))) htot
    rw [Complex.sub_re, hexp_re, hsum_val] at h1
    simpa using h1
  have him_err : |Real.sin x - x * (1 - x * x / 6 + (x * x) * (x * x) / 120 - (x * x) * (x * x) * (x * x) / 5040)| ≤
      (1 : ℝ) / (D : ℝ) := by
    have h1 := le_trans (Complex.abs_im_le_norm (Complex.exp z - ∑ m ∈ Finset.range 8, z ^ m / (m.factorial : ℂ))) htot
    rw [Complex.sub_im, hexp_im, hsum_val] at h1
    simpa using h1
  have hx2 := hI.mul_mem hI
  have hx4 := hx2.mul_mem hx2
  have hx6 := hx4.mul_mem hx2
  have hc_poly := ((Iv.one_mem.sub_mem (hx2.divNat_mem (by norm_num : 0 < 2))).add_mem
    (hx4.divNat_mem (by norm_num : 0 < 24))).sub_mem (hx6.divNat_mem (by norm_num : 0 < 720))
  have hs_poly := hI.mul_mem (((Iv.one_mem.sub_mem (hx2.divNat_mem (by norm_num : 0 < 6))).add_mem
    (hx4.divNat_mem (by norm_num : 0 < 120))).sub_mem (hx6.divNat_mem (by norm_num : 0 < 5040)))
  unfold cosSinSmall7
  exact ⟨hc_poly.widen_mem (by simpa using hre_err), hs_poly.widen_mem (by simpa using him_err)⟩

def doubleCS (cs : Iv × Iv) : Iv × Iv :=
  forceIv cs.1 fun c =>
  forceIv cs.2 fun s =>
  ((c.mul c).sub (s.mul s), (c.mul s).mulInt 2)

lemma doubleCS_mem {cs : Iv × Iv} {θ : ℝ} (h : cs.1.Mem (Real.cos θ) ∧ cs.2.Mem (Real.sin θ)) :
    (doubleCS cs).1.Mem (Real.cos (2 * θ)) ∧ (doubleCS cs).2.Mem (Real.sin (2 * θ)) := by
  unfold doubleCS
  simp only [forceIv_eq]
  have hc : Real.cos (2 * θ) = Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ := by
    rw [two_mul, Real.cos_add]
  have hs : Real.sin (2 * θ) = (2 : ℤ) * (Real.cos θ * Real.sin θ) := by
    rw [two_mul, Real.sin_add]; push_cast; ring
  exact ⟨hc ▸ (h.1.mul_mem h.1).sub_mem (h.2.mul_mem h.2),
         hs ▸ (h.1.mul_mem h.2).mulInt_mem 2⟩

def mulCS (a b : Iv × Iv) : Iv × Iv :=
  forceIv a.1 fun c1 =>
  forceIv a.2 fun s1 =>
  forceIv b.1 fun c2 =>
  forceIv b.2 fun s2 =>
  ((c1.mul c2).sub (s1.mul s2), (s1.mul c2).add (c1.mul s2))

lemma mulCS_mem {a b : Iv × Iv} {u v : ℝ}
    (ha : a.1.Mem (Real.cos u) ∧ a.2.Mem (Real.sin u))
    (hb : b.1.Mem (Real.cos v) ∧ b.2.Mem (Real.sin v)) :
    (mulCS a b).1.Mem (Real.cos (u + v)) ∧ (mulCS a b).2.Mem (Real.sin (u + v)) := by
  unfold mulCS
  simp only [forceIv_eq]
  rw [Real.cos_add, Real.sin_add]
  exact ⟨(ha.1.mul_mem hb.1).sub_mem (ha.2.mul_mem hb.2),
         (ha.2.mul_mem hb.1).add_mem (ha.1.mul_mem hb.2)⟩

def redK (theta : Iv) : ℤ :=
  (theta.lo + theta.hi + twoPiIv.lo) / (2 * twoPiIv.lo)

def redTheta (theta : Iv) : Iv :=
  theta.sub (twoPiIv.mulInt (redK theta))

def cosSin8 (theta : Iv) : Iv × Iv :=
  let r := redTheta theta
  let cs0 := cosSinSmall7 (r.divNat 8)
  doubleCS (doubleCS (doubleCS cs0))

lemma cosSin8_mem {theta : Iv} {x : ℝ} (hx : theta.Mem x)
    (hlo : -4 * (D : ℤ) ≤ (redTheta theta).lo) (hhi : (redTheta theta).hi ≤ 4 * (D : ℤ)) :
    (cosSin8 theta).1.Mem (Real.cos x) ∧ (cosSin8 theta).2.Mem (Real.sin x) := by
  set k := redK theta
  set r := x - (k : ℝ) * (2 * Real.pi)
  have hr_mem : (redTheta theta).Mem r :=
    hx.sub_mem (twoPiIv_mem.mulInt_mem k)
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hr_abs : |r| ≤ 4 := by
    rw [abs_le]
    have h1 : -(4 : ℝ) ≤ ((redTheta theta).lo : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hD]
      have hcast : ((-4 * (D : ℤ) : ℤ) : ℝ) ≤ ((redTheta theta).lo : ℝ) := by exact_mod_cast hlo
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast] at hcast; linarith
    have h2 : ((redTheta theta).hi : ℝ) / (D : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hD]
      have hcast : ((redTheta theta).hi : ℝ) ≤ ((4 * (D : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hcast; linarith
    exact ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
  have hr8_abs : |r / 8| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have h0 := cosSinSmall7_mem (hr_mem.divNat_mem (by norm_num : 0 < 8)) hr8_abs
  have h1 := doubleCS_mem h0
  have h2 := doubleCS_mem h1
  have h3 := doubleCS_mem h2
  have heq : 2 * (2 * (2 * (r / ((8 : ℕ) : ℝ)))) = r := by push_cast; ring
  rw [heq] at h3
  have hcos : Real.cos r = Real.cos x := Real.cos_sub_int_mul_two_pi x k
  have hsin : Real.sin r = Real.sin x := Real.sin_sub_int_mul_two_pi x k
  rw [hcos, hsin] at h3
  exact h3

def lipList : List ℕ :=
  [2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25]

def lipSumIv : Iv :=
  lipList.foldl (fun acc n =>
    let l := logIv25 n
    acc.add ((invSqrtIv25 n).mul (l.mul l))) Iv.zero

def checkLipUb : Bool := decide (lipSumIv.hi ≤ 34 * (D : ℤ))

lemma checkLipUb_ok : checkLipUb = true := by decide +kernel

lemma lipSum_le_34 :
    (∑ n ∈ lipList.toFinset, (Real.sqrt (n : ℝ))⁻¹ * (Real.log (n : ℝ)) ^ 2) ≤ 34 := by
  have hnodup : lipList.Nodup := by decide
  have hmem : ∀ L : List ℕ, L.Nodup → (∀ n ∈ L, 1 ≤ n ∧ n ≤ 25) →
      (L.foldl (fun acc n =>
        let l := logIv25 n
        acc.add ((invSqrtIv25 n).mul (l.mul l))) Iv.zero).Mem
      (∑ n ∈ L.toFinset, (Real.sqrt (n : ℝ))⁻¹ * (Real.log (n : ℝ)) ^ 2) := by
    intro L hnd hbd
    have haux : ∀ (init : Iv) (x : ℝ), init.Mem x →
        ∀ (M : List ℕ), M.Nodup → (∀ n ∈ M, 1 ≤ n ∧ n ≤ 25) →
        (M.foldl (fun acc n =>
          let l := logIv25 n
          acc.add ((invSqrtIv25 n).mul (l.mul l))) init).Mem
        (x + ∑ n ∈ M.toFinset, (Real.sqrt (n : ℝ))⁻¹ * (Real.log (n : ℝ)) ^ 2) := by
      intro init x hinit M
      induction M generalizing init x with
      | nil =>
        intro _ _
        simpa using hinit
      | cons a tl ih =>
        intro hnd' hbd'
        rw [List.nodup_cons] at hnd'
        have ha := hbd' a (by simp)
        have htl : ∀ n ∈ tl, 1 ≤ n ∧ n ≤ 25 := fun n hn => hbd' n (by simp [hn])
        have hstep : (init.add ((invSqrtIv25 a).mul ((logIv25 a).mul (logIv25 a)))).Mem
            (x + (Real.sqrt (a : ℝ))⁻¹ * (Real.log (a : ℝ)) ^ 2) := by
          have hl := logIv25_mem ha.1 ha.2
          have hsq : (Real.log (a : ℝ)) ^ 2 = Real.log (a : ℝ) * Real.log (a : ℝ) := sq _
          rw [hsq]
          exact hinit.add_mem ((invSqrtIv25_mem ha.1 ha.2).mul_mem (hl.mul_mem hl))
        have hrec := ih _ _ hstep hnd'.2 htl
        have hsum_cons : x + ∑ n ∈ (a :: tl).toFinset, (Real.sqrt (n : ℝ))⁻¹ * (Real.log (n : ℝ)) ^ 2 =
            (x + (Real.sqrt (a : ℝ))⁻¹ * (Real.log (a : ℝ)) ^ 2) +
            ∑ n ∈ tl.toFinset, (Real.sqrt (n : ℝ))⁻¹ * (Real.log (n : ℝ)) ^ 2 := by
          rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd'.1])]; ring
        rw [List.foldl_cons, hsum_cons]
        exact hrec
    simpa using haux Iv.zero 0 Iv.zero_mem L hnd hbd
  have hbd : ∀ n ∈ lipList, 1 ≤ n ∧ n ≤ 25 := by decide
  have hM := hmem lipList hnodup hbd
  have hle : lipSumIv.hi ≤ 34 * (D : ℤ) := of_decide_eq_true checkLipUb_ok
  have hcast : (lipSumIv.hi : ℝ) ≤ ((34 * (D : ℤ) : ℤ) : ℝ) := by exact_mod_cast hle
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hcast
  have hdiv : (lipSumIv.hi : ℝ) / (D : ℝ) ≤ 34 := by
    rw [div_le_iff₀ D_pos]; linarith
  exact le_trans hM.2 hdiv

/-! ### Section 2: Mod-5 Primitive Characters and Periodic Kernel `BChi` -/

lemma chi5_cases (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) :
    χ (2 : ZMod 5) = -1 ∨ χ (2 : ZMod 5) = Complex.I ∨ χ (2 : ZMod 5) = -Complex.I := by
  have h4 : (χ (2 : ZMod 5)) ^ 4 = 1 := by
    rw [← map_pow, show ((2 : ZMod 5) ^ 4) = 1 by decide, map_one]
  have hfac : (χ (2 : ZMod 5) - 1) * (χ (2 : ZMod 5) + 1) *
      (χ (2 : ZMod 5) - Complex.I) * (χ (2 : ZMod 5) + Complex.I) = 0 := by
    linear_combination h4 - ((χ (2 : ZMod 5)) ^ 2 - 1) * Complex.I_sq
  have hne1 : χ (2 : ZMod 5) ≠ 1 := by
    intro h2
    have h1 : χ = 1 := by
      ext u
      have hgen : ∀ x : (ZMod 5)ˣ, (x : ZMod 5) = 1 ∨ (x : ZMod 5) = 2 ∨
          (x : ZMod 5) = 2 ^ 2 ∨ (x : ZMod 5) = 2 ^ 3 := by decide
      change χ (u : ZMod 5) = (1 : DirichletCharacter ℂ 5) (u : ZMod 5)
      rw [MulChar.one_apply u.isUnit]
      rcases hgen u with h | h | h | h <;> simp [h, map_pow, h2]
    have hc : χ.conductor = 1 := h1 ▸ DirichletCharacter.conductor_one
    rw [DirichletCharacter.isPrimitive_def] at hχ
    omega
  rcases mul_eq_zero.mp hfac with h123 | h4'
  · rcases mul_eq_zero.mp h123 with h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact absurd (sub_eq_zero.mp h1') hne1
      · left; exact eq_neg_of_add_eq_zero_left h2'
    · right; left; exact sub_eq_zero.mp h3'
  · right; right; exact eq_neg_of_add_eq_zero_left h4'

lemma chi5_ne_one (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h1
  have hc : χ.conductor = 1 := h1 ▸ DirichletCharacter.conductor_one
  rw [DirichletCharacter.isPrimitive_def] at hχ
  omega

lemma chi5_zero (χ : DirichletCharacter ℂ 5) : χ (0 : ZMod 5) = 0 :=
  MulChar.map_nonunit χ (by decide : ¬ IsUnit (0 : ZMod 5))

lemma chi5_vals_of_two (χ : DirichletCharacter ℂ 5) :
    χ (1 : ZMod 5) = 1 ∧ χ (3 : ZMod 5) = (χ (2 : ZMod 5)) ^ 3 ∧
    χ (4 : ZMod 5) = (χ (2 : ZMod 5)) ^ 2 := by
  refine ⟨map_one χ, ?_, ?_⟩
  · rw [show (3 : ZMod 5) = 2 ^ 3 by decide, map_pow]
  · rw [show (4 : ZMod 5) = 2 ^ 2 by decide, map_pow]

lemma chi5_sum_four (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) :
    χ (1 : ZMod 5) + χ (2 : ZMod 5) + χ (3 : ZMod 5) + χ (4 : ZMod 5) = 0 := by
  rcases chi5_vals_of_two χ with ⟨h1, h3, h4⟩
  rw [h1, h3, h4]
  rcases chi5_cases χ hχ with h2 | h2 | h2 <;> rw [h2]
  · ring
  · linear_combination Complex.I * Complex.I_sq + Complex.I_sq
  · linear_combination -Complex.I * Complex.I_sq + Complex.I_sq

noncomputable def S1 (χ : DirichletCharacter ℂ 5) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (n % 5), χ ((r + 1 : ℕ) : ZMod 5)

lemma S1_mod (χ : DirichletCharacter ℂ 5) (n : ℕ) : S1 χ n = S1 χ (n % 5) := by
  simp [S1]

lemma S1_zero (χ : DirichletCharacter ℂ 5) : S1 χ 0 = 0 := by simp [S1]

lemma S1_four (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) : S1 χ 4 = 0 := by
  unfold S1
  simp only [show 4 % 5 = 4 by decide, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simpa [add_assoc] using chi5_sum_four χ hχ

lemma S1_mul_five (χ : DirichletCharacter ℂ 5) (m : ℕ) : S1 χ (5 * m) = 0 := by
  simp [S1]

lemma S1_succ_sub (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) (n : ℕ) :
    S1 χ (n + 1) - S1 χ n = χ ((n + 1 : ℕ) : ZMod 5) := by
  have hmod : ((n + 1 : ℕ) : ZMod 5) = (((n % 5) + 1 : ℕ) : ZMod 5) := by
    rw [← ZMod.natCast_mod (n + 1) 5, ← ZMod.natCast_mod (n % 5 + 1) 5]
    congr 1; omega
  rw [hmod]
  have hr : n % 5 < 5 := Nat.mod_lt n (by norm_num)
  have h4 := S1_four χ hχ
  have h0 := chi5_zero χ
  have hS : ∀ k : ℕ, S1 χ k = ∑ r ∈ Finset.range (k % 5), χ ((r + 1 : ℕ) : ZMod 5) := fun _ => rfl
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | heq
  · have hm : (n + 1) % 5 = n % 5 + 1 := by omega
    rw [hS (n + 1), hS n, hm, Finset.sum_range_succ]; ring
  · have hm : (n + 1) % 5 = 0 := by omega
    have h5z : (((n % 5) + 1 : ℕ) : ZMod 5) = 0 := by rw [heq]; decide
    rw [h5z, h0, hS (n + 1), hm, Finset.range_zero, Finset.sum_empty, S1_mod, heq, h4, sub_zero]

noncomputable def cChi (χ : DirichletCharacter ℂ 5) : ℂ :=
  (S1 χ 0 + S1 χ 1 + S1 χ 2 + S1 χ 3 + S1 χ 4) / 5

noncomputable def BChiNode (χ : DirichletCharacter ℂ 5) (r : ℕ) : ℂ :=
  ∑ j ∈ Finset.range r, (S1 χ j - cChi χ)

lemma BChiNode_zero (χ : DirichletCharacter ℂ 5) : BChiNode χ 0 = 0 := by simp [BChiNode]

lemma BChiNode_succ (χ : DirichletCharacter ℂ 5) (r : ℕ) :
    BChiNode χ (r + 1) = BChiNode χ r + (S1 χ r - cChi χ) := by
  simp [BChiNode, Finset.sum_range_succ]; ring

lemma BChiNode_five (χ : DirichletCharacter ℂ 5) : BChiNode χ 5 = 0 := by
  unfold BChiNode cChi
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

lemma cChi_vals (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) :
    (χ (2 : ZMod 5) = -1 → cChi χ = 0) ∧
    (χ (2 : ZMod 5) = Complex.I → cChi χ = (3 + Complex.I) / 5) ∧
    (χ (2 : ZMod 5) = -Complex.I → cChi χ = (3 - Complex.I) / 5) := by
  have hS0 : S1 χ 0 = 0 := S1_zero χ
  have hS4 : S1 χ 4 = 0 := S1_four χ hχ
  rcases chi5_vals_of_two χ with ⟨h1, h3, _⟩
  have h2z : (1 + 1 : ZMod 5) = 2 := by decide
  have h3z : (2 + 1 : ZMod 5) = 3 := by decide
  have hS1 : S1 χ 1 = 1 := by simp [S1, h1]
  have hS2 : S1 χ 2 = 1 + χ (2 : ZMod 5) := by
    simp [S1, Finset.sum_range_succ, h1, h2z]
  have hS3 : S1 χ 3 = 1 + χ (2 : ZMod 5) + (χ (2 : ZMod 5)) ^ 3 := by
    simp [S1, Finset.sum_range_succ, h1, h2z, h3z, h3]
  refine ⟨fun h2 => ?_, fun h2 => ?_, fun h2 => ?_⟩
  · unfold cChi; rw [hS0, hS1, hS2, hS3, hS4, h2]; ring
  · unfold cChi; rw [hS0, hS1, hS2, hS3, hS4, h2]
    linear_combination (Complex.I * Complex.I_sq) / 5
  · unfold cChi; rw [hS0, hS1, hS2, hS3, hS4, h2]
    linear_combination (-Complex.I * Complex.I_sq) / 5

lemma norm_cChi_le_one (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) :
    ‖cChi χ‖ ≤ 1 := by
  rcases cChi_vals χ hχ with ⟨hc1, hc2, hc3⟩
  rcases chi5_cases χ hχ with h2 | h2 | h2
  · rw [hc1 h2, norm_zero]; norm_num
  · rw [hc2 h2]
    have hsq : ‖(3 + Complex.I) / 5‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_div, div_pow, Complex.sq_norm, show ‖(5 : ℂ)‖ = 5 by norm_num]
      simp [Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg ((3 + Complex.I) / 5)]
  · rw [hc3 h2]
    have hsq : ‖(3 - Complex.I) / 5‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_div, div_pow, Complex.sq_norm, show ‖(5 : ℂ)‖ = 5 by norm_num]
      simp [Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg ((3 - Complex.I) / 5)]

lemma norm_S1_sub_cChi_le (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) (n : ℕ) :
    ‖S1 χ n - cChi χ‖ ≤ 5 := by
  have hS : ‖S1 χ n‖ ≤ 4 := by
    unfold S1
    calc ‖∑ r ∈ Finset.range (n % 5), χ ((r + 1 : ℕ) : ZMod 5)‖
        ≤ ∑ r ∈ Finset.range (n % 5), ‖χ ((r + 1 : ℕ) : ZMod 5)‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range (n % 5), (1 : ℝ) := Finset.sum_le_sum fun r _ => χ.norm_le_one _
      _ = ((n % 5 : ℕ) : ℝ) := by simp
      _ ≤ 4 := by exact_mod_cast (show n % 5 ≤ 4 by omega)
  exact le_trans (norm_sub_le _ _) (by linarith [norm_cChi_le_one χ hχ])

lemma norm_BChiNode_le_one (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) {r : ℕ} (hr : r ≤ 5) :
    ‖BChiNode χ r‖ ≤ 1 := by
  have hS0 : S1 χ 0 = 0 := S1_zero χ
  have hS4 : S1 χ 4 = 0 := S1_four χ hχ
  rcases chi5_vals_of_two χ with ⟨h1, h3, _⟩
  have h2z : (1 + 1 : ZMod 5) = 2 := by decide
  have h3z : (2 + 1 : ZMod 5) = 3 := by decide
  have hS1 : S1 χ 1 = 1 := by simp [S1, h1]
  have hS2 : S1 χ 2 = 1 + χ (2 : ZMod 5) := by simp [S1, Finset.sum_range_succ, h1, h2z]
  have hS3 : S1 χ 3 = 1 + χ (2 : ZMod 5) + (χ (2 : ZMod 5)) ^ 3 := by
    simp [S1, Finset.sum_range_succ, h1, h2z, h3z, h3]
  rcases cChi_vals χ hχ with ⟨hc1, hc2, hc3⟩
  have hnorm_le_of_sq : ∀ z : ℂ, Complex.normSq z ≤ 1 → ‖z‖ ≤ 1 := by
    intro z hz
    have hsq : ‖z‖ ^ 2 ≤ 1 := by rw [Complex.sq_norm]; exact hz
    nlinarith [norm_nonneg z]
  rcases chi5_cases χ hχ with h2 | h2 | h2
  · have hc := hc1 h2
    have hm13 : (-1 : ℂ) ^ 3 = -1 := by norm_num
    interval_cases r <;> apply hnorm_le_of_sq <;>
      simp [BChiNode, Finset.sum_range_succ, hS0, hS1, hS2, hS3, hS4, h2, hc, hm13, Complex.normSq_apply]
  · have hc := hc2 h2
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
    interval_cases r <;> apply hnorm_le_of_sq
    · simp [BChiNode]
    · simp [BChiNode, hS0, hc, Complex.normSq_apply]; norm_num
    · simp [BChiNode, Finset.sum_range_succ, hS0, hS1, hc, Complex.normSq_apply]; norm_num
    · simp [BChiNode, Finset.sum_range_succ, hS0, hS1, hS2, h2, hc, Complex.normSq_apply]; norm_num
    · simp [BChiNode, Finset.sum_range_succ, hS0, hS1, hS2, hS3, h2, hI3, hc, Complex.normSq_apply]; norm_num
    · rw [BChiNode_five]; simp
  · have hc := hc3 h2
    have hI3 : (-Complex.I : ℂ) ^ 3 = Complex.I := by linear_combination -Complex.I * Complex.I_sq
    interval_cases r <;> apply hnorm_le_of_sq
    · simp [BChiNode]
    · simp [BChiNode, hS0, hc, Complex.normSq_apply]; norm_num
    · simp [BChiNode, Finset.sum_range_succ, hS0, hS1, hc, Complex.normSq_apply]; norm_num
    · simp [BChiNode, Finset.sum_range_succ, hS0, hS1, hS2, h2, hc, Complex.normSq_apply]; norm_num
    · simp [BChiNode, Finset.sum_range_succ, hS0, hS1, hS2, hS3, h2, hI3, hc, Complex.normSq_apply]; norm_num
    · rw [BChiNode_five]; simp

noncomputable def BChi (χ : DirichletCharacter ℂ 5) (x : ℝ) : ℂ :=
  let u : ℝ := x - 5 * (⌊x / 5⌋ : ℝ)
  let r : ℕ := ⌊u⌋.toNat
  BChiNode χ r + ((u - (r : ℝ) : ℝ) : ℂ) * (S1 χ r - cChi χ)

lemma norm_BChi_le_one (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) (x : ℝ) :
    ‖BChi χ x‖ ≤ 1 := by
  unfold BChi
  set u : ℝ := x - 5 * (⌊x / 5⌋ : ℝ)
  have hu0 : 0 ≤ u := by
    have h := Int.floor_le (x / 5); linarith
  have hu5 : u < 5 := by
    have h := Int.lt_floor_add_one (x / 5); linarith
  have hfl_nn : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu0
  have hfl_lt : ⌊u⌋ < 5 := Int.floor_lt.mpr (by exact_mod_cast hu5)
  set r : ℕ := ⌊u⌋.toNat
  have hr_eq : (r : ℤ) = ⌊u⌋ := Int.toNat_of_nonneg hfl_nn
  have hr_le : r ≤ 4 := by omega
  set f : ℝ := u - (r : ℝ)
  have hf0 : 0 ≤ f := by
    have : (r : ℝ) = (⌊u⌋ : ℝ) := by exact_mod_cast hr_eq
    rw [show f = u - (⌊u⌋ : ℝ) by rw [← this]]; exact sub_nonneg.mpr (Int.floor_le u)
  have hf1 : f ≤ 1 := by
    have : (r : ℝ) = (⌊u⌋ : ℝ) := by exact_mod_cast hr_eq
    have h := Int.lt_floor_add_one u
    linarith
  have hconv : BChiNode χ r + (f : ℂ) * (S1 χ r - cChi χ) =
      ((1 - f : ℝ) : ℂ) * BChiNode χ r + (f : ℂ) * BChiNode χ (r + 1) := by
    rw [BChiNode_succ]; push_cast; ring
  rw [hconv]
  calc ‖((1 - f : ℝ) : ℂ) * BChiNode χ r + (f : ℂ) * BChiNode χ (r + 1)‖
      ≤ ‖((1 - f : ℝ) : ℂ) * BChiNode χ r‖ + ‖(f : ℂ) * BChiNode χ (r + 1)‖ := norm_add_le _ _
    _ = (1 - f) * ‖BChiNode χ r‖ + f * ‖BChiNode χ (r + 1)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg hf0]
    _ ≤ (1 - f) * 1 + f * 1 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (norm_BChiNode_le_one χ hχ (by omega)) (by linarith))
          (mul_le_mul_of_nonneg_left (norm_BChiNode_le_one χ hχ (by omega)) hf0)
    _ = 1 := by ring

lemma BChi_mul_five (χ : DirichletCharacter ℂ 5) (m : ℕ) :
    BChi χ ((5 * m : ℕ) : ℝ) = 0 := by
  unfold BChi
  have hdiv : ((5 * m : ℕ) : ℝ) / 5 = (m : ℝ) := by push_cast; ring
  have hfl : ⌊((5 * m : ℕ) : ℝ) / 5⌋ = (m : ℤ) := by rw [hdiv]; exact Int.floor_natCast m
  have hu : ((5 * m : ℕ) : ℝ) - 5 * (⌊((5 * m : ℕ) : ℝ) / 5⌋ : ℝ) = 0 := by
    rw [hfl]; push_cast; ring
  simp only [hu, Int.floor_zero, Int.toNat_zero, Nat.cast_zero, sub_zero, Complex.ofReal_zero,
    zero_mul, add_zero, BChiNode_zero]

lemma BChi_eq_affine_on_Icc (χ : DirichletCharacter ℂ 5) (k : ℕ) {x : ℝ}
    (hx1 : (k : ℝ) ≤ x) (hx2 : x ≤ ((k + 1 : ℕ) : ℝ)) :
    BChi χ x = BChiNode χ (k % 5) + ((x - (k : ℝ) : ℝ) : ℂ) * (S1 χ (k % 5) - cChi χ) := by
  have hkdiv : k = 5 * (k / 5) + k % 5 := (Nat.div_add_mod k 5).symm
  have hrm : k % 5 < 5 := Nat.mod_lt k (by norm_num)
  have hkR : (k : ℝ) = 5 * ((k / 5 : ℕ) : ℝ) + ((k % 5 : ℕ) : ℝ) := by exact_mod_cast hkdiv
  have hk1R : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  rcases lt_or_eq_of_le hx2 with hlt | rfl
  · have hfl5 : ⌊x / 5⌋ = ((k / 5 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      have hrmR : ((k % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show k % 5 ≤ 4 by omega)
      simp only [Int.cast_natCast]
      constructor <;> linarith
    unfold BChi; dsimp only
    rw [hfl5]
    have hu_eq : x - 5 * (((k / 5 : ℕ) : ℤ) : ℝ) = ((k % 5 : ℕ) : ℝ) + (x - (k : ℝ)) := by
      simp only [Int.cast_natCast]; linarith
    rw [hu_eq]
    have hfl_u : ⌊((k % 5 : ℕ) : ℝ) + (x - (k : ℝ))⌋ = ((k % 5 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      simp only [Int.cast_natCast]
      constructor <;> linarith
    rw [hfl_u, Int.toNat_natCast]
    have hsub_u : ((k % 5 : ℕ) : ℝ) + (x - (k : ℝ)) - ((k % 5 : ℕ) : ℝ) = x - (k : ℝ) := by ring
    rw [hsub_u]
  · have hsub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by linarith
    rw [hsub, Complex.ofReal_one, one_mul, ← BChiNode_succ]
    rcases Nat.lt_or_eq_of_le (show k % 5 ≤ 4 by omega) with hlt4 | heq4
    · have hfl5 : ⌊((k + 1 : ℕ) : ℝ) / 5⌋ = ((k / 5 : ℕ) : ℤ) := by
        rw [Int.floor_eq_iff]
        have hrmR : ((k % 5 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show k % 5 ≤ 3 by omega)
        simp only [Int.cast_natCast]
        constructor <;> linarith
      unfold BChi; dsimp only
      rw [hfl5]
      have hu_eq : ((k + 1 : ℕ) : ℝ) - 5 * (((k / 5 : ℕ) : ℤ) : ℝ) = (((k % 5 + 1 : ℕ) : ℝ)) := by
        simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_one]; linarith
      rw [hu_eq, Int.floor_natCast, Int.toNat_natCast, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
    · have hm5 : k + 1 = 5 * (k / 5 + 1) := by omega
      rw [hm5, BChi_mul_five, heq4, BChiNode_five]

lemma measurable_BChi (χ : DirichletCharacter ℂ 5) : Measurable (BChi χ) := by
  unfold BChi
  have hfl5 : Measurable (fun x : ℝ => (⌊x / 5⌋ : ℝ)) :=
    Monotone.measurable (fun a b h => Int.cast_le.mpr (Int.floor_mono (div_le_div_of_nonneg_right h (by norm_num))))
  have hu : Measurable (fun x : ℝ => x - 5 * (⌊x / 5⌋ : ℝ)) :=
    measurable_id.sub (hfl5.const_mul 5)
  have hr : Measurable (fun x : ℝ => ⌊x - 5 * (⌊x / 5⌋ : ℝ)⌋.toNat) := by
    have hfl_int : Measurable (fun y : ℝ => ⌊y⌋) := by
      refine measurable_to_countable fun y => ?_
      have hpre : (fun z : ℝ => ⌊z⌋) ⁻¹' ({⌊y⌋} : Set ℤ) = Set.Ico ((⌊y⌋ : ℤ) : ℝ) (((⌊y⌋ : ℤ) : ℝ) + 1) := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, Int.floor_eq_iff]
      rw [hpre]; exact measurableSet_Ico
    exact (measurable_from_top : Measurable Int.toNat).comp (hfl_int.comp hu)
  have h1 : Measurable (fun x : ℝ => BChiNode χ ⌊x - 5 * (⌊x / 5⌋ : ℝ)⌋.toNat) :=
    (measurable_from_top : Measurable (BChiNode χ)).comp hr
  have h2 : Measurable (fun x : ℝ => ((((x - 5 * (⌊x / 5⌋ : ℝ)) -
      (⌊x - 5 * (⌊x / 5⌋ : ℝ)⌋.toNat : ℝ)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (hu.sub ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp hr))
  have h3 : Measurable (fun x : ℝ => S1 χ ⌊x - 5 * (⌊x / 5⌋ : ℝ)⌋.toNat - cChi χ) :=
    ((measurable_from_top : Measurable (S1 χ)).comp hr).sub measurable_const
  exact h1.add (h2.mul h3)

/-! ### Section 3: Two-Step Abel Summation and Analytic Continuation of `L(χ, s)` -/

lemma hasDerivAt_ofReal_cpow_const (z : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
  have h1 : HasDerivAt (fun w : ℂ => w ^ z) (z * (x : ℂ) ^ (z - 1)) (x : ℂ) := by
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id (x : ℂ)).cpow_const (c := z) (Or.inl (by simp [hx]))
  exact h1.comp_ofReal

lemma abel2_unit_step (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) (s : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    χ ((k + 1 : ℕ) : ZMod 5) * ((k + 1 : ℕ) : ℂ) ^ (-s) =
      (S1 χ (k + 1) - cChi χ) * ((k + 1 : ℕ) : ℂ) ^ (-s) -
      (S1 χ k - cChi χ) * (k : ℂ) ^ (-s) +
      s * (BChi χ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℂ) ^ (-s - 1) -
           BChi χ (k : ℝ) * (k : ℂ) ^ (-s - 1)) +
      s * (s + 1) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hk_pos : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), 0 < x := by
    intro x hx; rw [Set.uIcc_of_le hle] at hx
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    linarith [hx.1]
  have hcont_pow : ∀ z : ℂ, ContinuousOn (fun x : ℝ => (x : ℂ) ^ z) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    fun z x hx => (hasDerivAt_ofReal_cpow_const z (hk_pos x hx)).continuousAt.continuousWithinAt
  have hftc : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (-s) * (x : ℂ) ^ (-s - 1) =
      ((k + 1 : ℕ) : ℂ) ^ (-s) - (k : ℂ) ^ (-s) := by
    have hd : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x :=
      fun x hx => hasDerivAt_ofReal_cpow_const (-s) (hk_pos x hx)
    have hint : IntervalIntegrable (fun x : ℝ => (-s) * (x : ℂ) ^ (-s - 1)) MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      ContinuousOn.intervalIntegrable (continuousOn_const.mul (hcont_pow (-s - 1)))
    simpa [Nat.cast_add, Nat.cast_one] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  set g : ℝ → ℂ := fun x => BChiNode χ (k % 5) + ((x - (k : ℝ) : ℝ) : ℂ) * (S1 χ (k % 5) - cChi χ)
  have hg_eq : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), BChi χ x = g x := by
    intro x hx; rw [Set.uIcc_of_le hle] at hx
    exact BChi_eq_affine_on_Icc χ k hx.1 hx.2
  have hg_deriv : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt g (S1 χ (k % 5) - cChi χ) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => ((t - (k : ℝ) : ℝ) : ℂ)) (1 : ℂ) x := by
      simpa only [Complex.ofReal_sub, Complex.ofRealCLM_apply, Complex.ofReal_one] using
        (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const ((k : ℝ) : ℂ)
    have hmul := hlin.mul_const (S1 χ (k % 5) - cChi χ)
    have hadd := (hasDerivAt_const x (BChiNode χ (k % 5))).fun_add hmul
    simpa only [zero_add, one_mul] using hadd
  have hv_deriv : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s - 1)) ((-s - 1) * (x : ℂ) ^ (-s - 2)) x := by
    intro x hx
    have h := hasDerivAt_ofReal_cpow_const (-s - 1) (hk_pos x hx)
    have heq : (-s - 1 : ℂ) - 1 = -s - 2 := by ring
    rw [heq] at h; exact h
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_deriv hv_deriv
    (ContinuousOn.intervalIntegrable continuousOn_const)
    (ContinuousOn.intervalIntegrable (continuousOn_const.mul (hcont_pow (-s - 2))))
  have hg_k : g (k : ℝ) = BChi χ (k : ℝ) := (hg_eq (k : ℝ) (Set.left_mem_uIcc)).symm
  have hg_k1 : g ((k + 1 : ℕ) : ℝ) = BChi χ ((k + 1 : ℕ) : ℝ) := (hg_eq ((k + 1 : ℕ) : ℝ) (Set.right_mem_uIcc)).symm
  have hint_congr : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x * ((-s - 1) * (x : ℂ) ^ (-s - 2)) =
      (-s - 1) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [hg_eq x hx]; ring
  have hint_const : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (S1 χ (k % 5) - cChi χ) * (x : ℂ) ^ (-s - 1) =
      (S1 χ k - cChi χ) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s - 1) := by
    rw [← S1_mod χ k, intervalIntegral.integral_const_mul]
  rw [hg_k, hg_k1, hint_congr, hint_const] at hibp
  have hftc' : (-s) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s - 1) =
      ((k + 1 : ℕ) : ℂ) ^ (-s) - (k : ℂ) ^ (-s) := by
    rw [← intervalIntegral.integral_const_mul]; exact hftc
  have hdiff := S1_succ_sub χ hχ k
  have hk_cast : (((k + 1 : ℕ) : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by norm_cast
  have hk_cast0 : ((k : ℝ) : ℂ) = (k : ℂ) := by norm_cast
  rw [hk_cast, hk_cast0] at hibp
  linear_combination -hdiff * ((k + 1 : ℕ) : ℂ) ^ (-s)
    + (S1 χ k - cChi χ) * hftc'
    + s * hibp

noncomputable def LMain25 (χ : DirichletCharacter ℂ 5) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc (1 : ℕ) 25, χ (n : ZMod 5) * (n : ℂ) ^ (-s)) +
  cChi χ * (25 : ℂ) ^ (-s)

noncomputable def LRem25 (χ : DirichletCharacter ℂ 5) (s : ℂ) : ℂ :=
  s * (s + 1) * ∫ x in Set.Ioi (25 : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2)

noncomputable def LCont25 (χ : DirichletCharacter ℂ 5) (s : ℂ) : ℂ :=
  LMain25 χ s + LRem25 χ s

lemma integrableOn_BChi_cpow (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) {s : ℂ} (hs : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun x : ℝ => BChi χ x * (x : ℂ) ^ (-s - 2)) (Set.Ioi (25 : ℝ)) MeasureTheory.volume := by
  have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi (25 : ℝ)) MeasureTheory.volume :=
    (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 25)).mpr (by norm_num)
  refine hdom.mono' ?_ ?_
  · have hpow : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 2))
        (MeasureTheory.volume.restrict (Set.Ioi (25 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
      exact (hasDerivAt_ofReal_cpow_const (-s - 2) (lt_trans (by norm_num) hx)).continuousAt.continuousWithinAt
    exact (measurable_BChi χ).aestronglyMeasurable.mul hpow
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := by linarith [Set.mem_Ioi.mp hx]
    have hx_pos : 0 < x := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (-s - 2).re ≤ -2 := by simp; linarith
    have hpow_le : x ^ (-s - 2).re ≤ x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hre
    calc ‖BChi χ x‖ * x ^ (-s - 2).re ≤ 1 * x ^ (-2 : ℝ) :=
          mul_le_mul (norm_BChi_le_one χ hχ x) hpow_le (Real.rpow_nonneg hx_pos.le _) zero_le_one
      _ = x ^ (-2 : ℝ) := one_mul _

lemma LCont25_eq_LFunction_of_one_lt_re (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive)
    {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = LCont25 χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsumm_L : LSeriesSummable (fun n : ℕ => χ (n : ZMod 5)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hsum_shift : LSeries (fun n : ℕ => χ (n : ZMod 5)) s =
      ∑' n : ℕ, χ ((n + 1 : ℕ) : ZMod 5) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    unfold LSeries
    rw [← hsumm_L.sum_add_tsum_nat_add 1, Finset.sum_range_one, LSeries.term_zero, zero_add]
    congr 1; ext n
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, ← Complex.cpow_neg]
  rw [hsum_shift]
  have hsumm : Summable (fun n : ℕ => χ ((n + 1 : ℕ) : ZMod 5) * ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have h := hsumm_L.comp_injective (add_left_injective 1)
    exact h.congr fun n => by
      simp only [Function.comp_apply, LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, Complex.cpow_neg]
  have htel : ∀ M : ℕ, 25 ≤ M →
      (∑ n ∈ Finset.range M, χ ((n + 1 : ℕ) : ZMod 5) * ((n + 1 : ℕ) : ℂ) ^ (-s)) =
        LMain25 χ s +
        (S1 χ M - cChi χ) * (M : ℂ) ^ (-s) +
        s * BChi χ (M : ℝ) * (M : ℂ) ^ (-s - 1) +
        s * (s + 1) * ∫ x in (25 : ℝ)..(M : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have h25 : ∑ n ∈ Finset.range 25, χ ((n + 1 : ℕ) : ZMod 5) * ((n + 1 : ℕ) : ℂ) ^ (-s) =
          ∑ n ∈ Finset.Icc (1 : ℕ) 25, χ (n : ZMod 5) * (n : ℂ) ^ (-s) := by
        rw [show Finset.Icc (1 : ℕ) 25 = (Finset.range 25).map ⟨(· + 1), add_left_injective 1⟩ by decide]
        simp only [Finset.sum_map]; rfl
      have hS25 : S1 χ 25 = 0 := S1_mul_five χ 5
      have hB25 : BChi χ (25 : ℝ) = 0 := by simpa using BChi_mul_five χ 5
      rw [h25, LMain25, hS25]
      simp only [Nat.cast_ofNat, hB25, intervalIntegral.integral_same, mul_zero, zero_mul, add_zero]
      ring
    | succ m hm ih =>
      rw [Finset.sum_range_succ, ih]
      have hint_split : ∫ x in (25 : ℝ)..((m + 1 : ℕ) : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2) =
          (∫ x in (25 : ℝ)..(m : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2)) +
          (∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2)) := by
        have hint_all := integrableOn_BChi_cpow χ hχ (by linarith : 0 < s.re)
        have h1 : IntervalIntegrable (fun x : ℝ => BChi χ x * (x : ℂ) ^ (-s - 2)) MeasureTheory.volume 25 (m : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hm)]
          exact hint_all.mono_set (fun x hx => hx.1)
        have h2 : IntervalIntegrable (fun x : ℝ => BChi χ x * (x : ℂ) ^ (-s - 2)) MeasureTheory.volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)]
          exact hint_all.mono_set (fun x hx => lt_of_le_of_lt (by exact_mod_cast hm) hx.1)
        exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
      rw [hint_split]
      have hstep := abel2_unit_step χ hχ s (by omega : 1 ≤ m)
      linear_combination hstep
  have htend_lhs : Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, χ ((n + 1 : ℕ) : ZMod 5) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      Filter.atTop (nhds (∑' n : ℕ, χ ((n + 1 : ℕ) : ZMod 5) * ((n + 1 : ℕ) : ℂ) ^ (-s))) :=
    hsumm.hasSum.tendsto_sum_nat
  have hpow_zero : ∀ c : ℂ, c.re < 0 →
      Filter.Tendsto (fun M : ℕ => (M : ℂ) ^ c) Filter.atTop (nhds (0 : ℂ)) := by
    intro c hc
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hreal : Filter.Tendsto (fun M : ℕ => ((M : ℝ) ^ c.re)) Filter.atTop (nhds (0 : ℝ)) :=
      (tendsto_rpow_neg_atTop (show 0 < -c.re by linarith)).comp tendsto_natCast_atTop_atTop |>.congr fun M => by
        simp [neg_neg]
    refine hreal.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM_pos]
  have ht1 : Filter.Tendsto (fun M : ℕ => (S1 χ M - cChi χ) * (M : ℂ) ^ (-s)) Filter.atTop (nhds (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : Filter.Tendsto (fun M : ℕ => (5 : ℝ) * ‖(M : ℂ) ^ (-s)‖) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (5 : ℝ))).mul (tendsto_zero_iff_norm_tendsto_zero.mp (hpow_zero (-s) (by simp; linarith)))
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun M => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_S1_sub_cChi_le χ hχ M) (norm_nonneg _)) hbd
  have ht2 : Filter.Tendsto (fun M : ℕ => s * BChi χ (M : ℝ) * (M : ℂ) ^ (-s - 1)) Filter.atTop (nhds (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : Filter.Tendsto (fun M : ℕ => ‖s‖ * ‖(M : ℂ) ^ (-s - 1)‖) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := ‖s‖)).mul (tendsto_zero_iff_norm_tendsto_zero.mp (hpow_zero (-s - 1) (by simp; linarith)))
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun M => by
        rw [norm_mul, norm_mul]
        calc ‖s‖ * ‖BChi χ (M : ℝ)‖ * ‖(M : ℂ) ^ (-s - 1)‖
            ≤ ‖s‖ * 1 * ‖(M : ℂ) ^ (-s - 1)‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_BChi_le_one χ hχ _) (norm_nonneg s)) (norm_nonneg _)
          _ = ‖s‖ * ‖(M : ℂ) ^ (-s - 1)‖ := by ring) hbd
  have ht_int : Filter.Tendsto (fun M : ℕ => ∫ x in (25 : ℝ)..(M : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2))
      Filter.atTop (nhds (∫ x in Set.Ioi (25 : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2))) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 25
      (integrableOn_BChi_cpow χ hχ (by linarith : 0 < s.re)) Filter.tendsto_id).comp tendsto_natCast_atTop_atTop
  have htend_rhs : Filter.Tendsto (fun M : ℕ =>
        LMain25 χ s + (S1 χ M - cChi χ) * (M : ℂ) ^ (-s) + s * BChi χ (M : ℝ) * (M : ℂ) ^ (-s - 1) +
        s * (s + 1) * ∫ x in (25 : ℝ)..(M : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2))
      Filter.atTop (nhds (LCont25 χ s)) := by
    have h := (((tendsto_const_nhds (x := LMain25 χ s)).add ht1).add ht2).add
      ((tendsto_const_nhds (x := s * (s + 1))).mul ht_int)
    simpa only [LCont25, LRem25, add_zero] using h
  have htend_rhs' : Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, χ ((n + 1 : ℕ) : ZMod 5) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      Filter.atTop (nhds (LCont25 χ s)) :=
    htend_rhs.congr' (by filter_upwards [Filter.eventually_ge_atTop 25] with M hM; exact (htel M hM).symm)
  exact tendsto_nhds_unique htend_lhs htend_rhs'

noncomputable def LRem25' (χ : DirichletCharacter ℂ 5) (s : ℂ) : ℂ :=
  (2 * s + 1) * (∫ x in Set.Ioi (25 : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2)) -
  s * (s + 1) * (∫ x in Set.Ioi (25 : ℝ), BChi χ x * (Real.log x : ℂ) * (x : ℂ) ^ (-s - 2))

lemma hasDerivAt_LRem25 (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    HasDerivAt (LRem25 χ) (LRem25' χ s₀) s₀ := by
  set F : ℂ → ℝ → ℂ := fun z x => BChi χ x * (x : ℂ) ^ (-z - 2)
  set F' : ℂ → ℝ → ℂ := fun z x => BChi χ x * ((x : ℂ) ^ (-z - 2) * (-(Real.log x : ℂ)))
  set μ := MeasureTheory.volume.restrict (Set.Ioi (25 : ℝ))
  have hr_pos : (0 : ℝ) < s₀.re / 2 := by linarith
  have hball_re : ∀ z ∈ Metric.ball s₀ (s₀.re / 2), 0 < z.re := by
    intro z hz
    have hdist : |z.re - s₀.re| < s₀.re / 2 := by
      have h1 : ‖z - s₀‖ < s₀.re / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have h2 := Complex.abs_re_le_norm (z - s₀)
      rw [Complex.sub_re] at h2; linarith
    linarith [(abs_lt.mp hdist).1]
  have hF_meas : ∀ᶠ z in nhds s₀, MeasureTheory.AEStronglyMeasurable (F z) μ := by
    filter_upwards [Metric.ball_mem_nhds s₀ hr_pos] with z hz
    exact (integrableOn_BChi_cpow χ hχ (hball_re z hz)).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F s₀) μ :=
    integrableOn_BChi_cpow χ hχ hs₀
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' s₀) μ := by
    have h1 := (integrableOn_BChi_cpow χ hχ hs₀).aestronglyMeasurable
    have hlog : Measurable (fun x : ℝ => (-(Real.log x : ℂ))) :=
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg
    have heq : F' s₀ = fun x => F s₀ x * (-(Real.log x : ℂ)) := by funext x; simp only [F, F']; ring
    rw [heq]; exact h1.mul hlog.aestronglyMeasurable
  have hbound_int : MeasureTheory.Integrable (fun x : ℝ => (2 : ℝ) * x ^ (-3 / 2 : ℝ)) μ :=
    ((integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 25)).mpr (by norm_num)).const_mul 2
  have hF'_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s₀ (s₀.re / 2), ‖F' z x‖ ≤ (2 : ℝ) * x ^ (-3 / 2 : ℝ) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx z hz
    have hx25 : 25 < x := Set.mem_Ioi.mp hx
    have hx1 : 1 ≤ x := by linarith
    have hx_pos : 0 < x := by linarith
    have hz_pos : 0 < z.re := hball_re z hz
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlog_le : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
        rw [Real.log_sqrt hx_pos.le]; ring
      rw [Real.sqrt_eq_rpow] at h1 h2
      linarith
    have hpow_le : x ^ (-z - 2).re ≤ x ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by simp; linarith)
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
        Complex.norm_of_nonneg hlog_nn]
    calc ‖BChi χ x‖ * (x ^ (-z - 2).re * Real.log x)
        ≤ 1 * (x ^ (-2 : ℝ) * (2 * x ^ (1 / 2 : ℝ))) :=
          mul_le_mul (norm_BChi_le_one χ hχ x)
            (mul_le_mul hpow_le hlog_le hlog_nn (Real.rpow_nonneg hx_pos.le _))
            (mul_nonneg (Real.rpow_nonneg hx_pos.le _) hlog_nn) zero_le_one
      _ = 2 * (x ^ (-2 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * x ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; congr 2; norm_num
  have hF_deriv : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s₀ (s₀.re / 2), HasDerivAt (fun w => F w x) (F' z x) z := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx z _
    have hx_pos : 0 < x := lt_trans (by norm_num) (Set.mem_Ioi.mp hx)
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
    have hlogC : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx_pos.le).symm
    have hfun : (fun w : ℂ => (x : ℂ) ^ (-w - 2)) = (fun w : ℂ => Complex.exp ((-w - 2) * (Real.log x : ℂ))) := by
      funext w; rw [Complex.cpow_def_of_ne_zero hx_ne, hlogC, mul_comm]
    have hd_pow : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w - 2)) ((x : ℂ) ^ (-z - 2) * (-(Real.log x : ℂ))) z := by
      rw [hfun]
      have hd := (((hasDerivAt_id z).neg.sub_const 2).mul_const (Real.log x : ℂ)).cexp
      simp only [Pi.neg_apply, id_eq] at hd
      have hcp : Complex.exp ((-z - 2) * (Real.log x : ℂ)) = (x : ℂ) ^ (-z - 2) := by
        rw [Complex.cpow_def_of_ne_zero hx_ne, hlogC, mul_comm]
      rw [hcp] at hd
      exact (by ring : (x : ℂ) ^ (-z - 2) * (-1 * (Real.log x : ℂ)) = (x : ℂ) ^ (-z - 2) * -(Real.log x : ℂ)) ▸ hd
    exact hd_pow.const_mul (BChi χ x)
  have hint_deriv : HasDerivAt (fun z : ℂ => ∫ x in Set.Ioi (25 : ℝ), F z x)
      (∫ x in Set.Ioi (25 : ℝ), F' s₀ x) s₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hr_pos)
      hF_meas hF_int hF'_meas hF'_bound hbound_int hF_deriv).2
  have hpoly : HasDerivAt (fun z : ℂ => z * (z + 1)) (2 * s₀ + 1) s₀ := by
    have h := (hasDerivAt_id s₀).fun_mul ((hasDerivAt_id s₀).add_const 1)
    exact (by ring : 1 * (s₀ + 1) + s₀ * 1 = 2 * s₀ + 1) ▸ h
  have hprod := hpoly.fun_mul hint_deriv
  have hint_neg : ∫ x in Set.Ioi (25 : ℝ), F' s₀ x =
      -(∫ x in Set.Ioi (25 : ℝ), BChi χ x * (Real.log x : ℂ) * (x : ℂ) ^ (-s₀ - 2)) := by
    rw [← MeasureTheory.integral_neg]
    congr 1; funext x; dsimp only [F']; ring
  rw [hint_neg] at hprod
  have heq : (2 * s₀ + 1) * (∫ x in Set.Ioi (25 : ℝ), BChi χ x * (x : ℂ) ^ (-s₀ - 2)) +
      s₀ * (s₀ + 1) * -(∫ x in Set.Ioi (25 : ℝ), BChi χ x * (Real.log x : ℂ) * (x : ℂ) ^ (-s₀ - 2)) =
      LRem25' χ s₀ := by
    unfold LRem25'; ring
  exact heq ▸ hprod

lemma hasDerivAt_nat_cpow_neg (n : ℕ) (hn : 1 ≤ n) (s : ℂ) :
    HasDerivAt (fun z : ℂ => (n : ℂ) ^ (-z)) (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
  have hlogC : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  have hfun : (fun z : ℂ => (n : ℂ) ^ (-z)) = (fun z : ℂ => Complex.exp ((-z) * (Real.log (n : ℝ) : ℂ))) := by
    funext z; rw [Complex.cpow_def_of_ne_zero hn_ne, hlogC, mul_comm]
  rw [hfun]
  have hd := ((hasDerivAt_id s).neg.mul_const (Real.log (n : ℝ) : ℂ)).cexp
  simp only [Pi.neg_apply, id_eq] at hd
  have hcp : Complex.exp ((-s) * (Real.log (n : ℝ) : ℂ)) = (n : ℂ) ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero hn_ne, hlogC, mul_comm]
  rw [hcp] at hd
  exact (by ring : (n : ℂ) ^ (-s) * (-1 * (Real.log (n : ℝ) : ℂ)) = -(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) ▸ hd

noncomputable def LMain25' (χ : DirichletCharacter ℂ 5) (s : ℂ) : ℂ :=
  -(∑ n ∈ Finset.Icc (2 : ℕ) 25, χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) -
  cChi χ * (Real.log (25 : ℝ) : ℂ) * (25 : ℂ) ^ (-s)

lemma hasDerivAt_LMain25 (χ : DirichletCharacter ℂ 5) (s : ℂ) :
    HasDerivAt (LMain25 χ) (LMain25' χ s) s := by
  have hsum : HasDerivAt (fun z : ℂ => ∑ n ∈ Finset.Icc (1 : ℕ) 25, χ (n : ZMod 5) * (n : ℂ) ^ (-z))
      (∑ n ∈ Finset.Icc (1 : ℕ) 25, χ (n : ZMod 5) * (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s))) s :=
    HasDerivAt.fun_sum (u := Finset.Icc (1 : ℕ) 25) fun n hn =>
      (hasDerivAt_nat_cpow_neg n (Finset.mem_Icc.mp hn).1 s).const_mul (χ (n : ZMod 5))
  have h25 : HasDerivAt (fun z : ℂ => cChi χ * (25 : ℂ) ^ (-z))
      (cChi χ * (-(Real.log (25 : ℝ) : ℂ) * (25 : ℂ) ^ (-s))) s := by
    have h := (hasDerivAt_nat_cpow_neg 25 (by norm_num) s).const_mul (cChi χ)
    simpa only [Nat.cast_ofNat] using h
  have hall := hsum.fun_add h25
  have heq : (∑ n ∈ Finset.Icc (1 : ℕ) 25, χ (n : ZMod 5) * (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s))) +
      cChi χ * (-(Real.log (25 : ℝ) : ℂ) * (25 : ℂ) ^ (-s)) = LMain25' χ s := by
    have hIcc : Finset.Icc (1 : ℕ) 25 = insert 1 (Finset.Icc (2 : ℕ) 25) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, Real.log_one, Complex.ofReal_zero, neg_zero, zero_mul, mul_zero, zero_add]
    unfold LMain25'
    have hneg : ∑ n ∈ Finset.Icc (2 : ℕ) 25, χ (n : ZMod 5) * (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
        -(∑ n ∈ Finset.Icc (2 : ℕ) 25, χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro n _; ring
    rw [hneg]; ring
  exact heq ▸ hall

lemma LCont25_eq_LFunction (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = LCont25 χ s := by
  set U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hL_diff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction (chi5_ne_one χ hχ)).differentiableOn
  have hC_diff : DifferentiableOn ℂ (LCont25 χ) U := fun z hz =>
    ((hasDerivAt_LMain25 χ z).fun_add (hasDerivAt_LRem25 χ hχ hz)).differentiableAt.differentiableWithinAt
  have hL_ana : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U := hL_diff.analyticOnNhd hU_open
  have hC_ana : AnalyticOnNhd ℂ (LCont25 χ) U := hC_diff.analyticOnNhd hU_open
  have hz0 : (2 : ℂ) ∈ U := by change (0 : ℝ) < (2 : ℂ).re; simp
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds (2 : ℂ)] LCont25 χ := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) := hopen.mem_nhds (by change (1 : ℝ) < (2 : ℂ).re; simp)
    filter_upwards [hmem] with z hz
    exact LCont25_eq_LFunction_of_one_lt_re χ hχ hz
  exact hL_ana.eqOn_of_preconnected_of_eventuallyEq hC_ana hU_conn hz0 hev hs

lemma deriv_LFunction_eq (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) {s : ℂ} (hs : 0 < s.re) :
    deriv (DirichletCharacter.LFunction χ) s = LMain25' χ s + LRem25' χ s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds s] LCont25 χ := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact LCont25_eq_LFunction χ hχ hz
  rw [hev.deriv_eq]
  exact ((hasDerivAt_LMain25 χ s).fun_add (hasDerivAt_LRem25 χ hχ hs)).deriv

lemma LRem25'_norm_le (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive)
    {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 55 / 16) :
    ‖LRem25' χ (1 / 2 + (t : ℂ) * Complex.I)‖ ≤ 31 / 100 := by
  set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hn_2s1 : ‖2 * s + 1‖ ≤ 717 / 100 := by
    have hsq : ‖2 * s + 1‖ ^ 2 ≤ (717 / 100 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [hs_re, hs_im]; nlinarith
    nlinarith [norm_nonneg (2 * s + 1)]
  have hn_ss1 : ‖s * (s + 1)‖ ≤ 1303 / 100 := by
    have hsq : ‖s * (s + 1)‖ ^ 2 ≤ (1303 / 100 : ℝ) ^ 2 := by
      rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [hs_re, hs_im]
      have ht2_le : t * t ≤ (55 / 16 : ℝ) * (55 / 16 : ℝ) := by nlinarith
      have h1 : 1 / 4 + t * t ≤ 1 / 4 + (55 / 16 : ℝ) * (55 / 16) := by linarith
      have h2 : 9 / 4 + t * t ≤ 9 / 4 + (55 / 16 : ℝ) * (55 / 16) := by linarith
      have hprod := mul_le_mul h1 h2 (by nlinarith) (by norm_num)
      linarith
    nlinarith [norm_nonneg (s * (s + 1))]
  have hint1 : ‖∫ x in Set.Ioi (25 : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2)‖ ≤
      ∫ x in Set.Ioi (25 : ℝ), x ^ (-5 / 2 : ℝ) := by
    have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-5 / 2 : ℝ)) (Set.Ioi (25 : ℝ)) MeasureTheory.volume :=
      (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 25)).mpr (by norm_num)
    refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
    refine MeasureTheory.integral_mono_ae (integrableOn_BChi_cpow χ hχ (by rw [hs_re]; norm_num)).norm hdom ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := lt_trans (by norm_num) (Set.mem_Ioi.mp hx)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (-s - 2).re = -5 / 2 := by simp [hs_re]; norm_num
    rw [hre]
    calc ‖BChi χ x‖ * x ^ (-5 / 2 : ℝ) ≤ 1 * x ^ (-5 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (norm_BChi_le_one χ hχ x) (Real.rpow_nonneg hx_pos.le _)
      _ = x ^ (-5 / 2 : ℝ) := one_mul _
  have hint2_int : MeasureTheory.IntegrableOn (fun x : ℝ => Real.log x * x ^ (-5 / 2 : ℝ))
      (Set.Ioi (25 : ℝ)) MeasureTheory.volume := by
    have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => (2 : ℝ) * x ^ (-2 : ℝ)) (Set.Ioi (25 : ℝ)) MeasureTheory.volume :=
      ((integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 25)).mpr (by norm_num)).const_mul 2
    refine hdom.mono' ?_ ?_
    · exact (Real.measurable_log.mul (measurable_id.pow_const (-5 / 2 : ℝ))).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hx25 : 25 < x := Set.mem_Ioi.mp hx
      have hx_pos : 0 < x := by linarith
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hlog_le : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)
        have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx_pos.le]; ring
        rw [Real.sqrt_eq_rpow] at h1 h2; linarith
      rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (Real.rpow_nonneg hx_pos.le _))]
      calc Real.log x * x ^ (-5 / 2 : ℝ) ≤ (2 * x ^ (1 / 2 : ℝ)) * x ^ (-5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hx_pos.le _)
        _ = 2 * (x ^ (1 / 2 : ℝ) * x ^ (-5 / 2 : ℝ)) := by ring
        _ = 2 * x ^ (-2 : ℝ) := by rw [← Real.rpow_add hx_pos]; congr 2; norm_num
  have hint2_B : MeasureTheory.IntegrableOn (fun x : ℝ => BChi χ x * (Real.log x : ℂ) * (x : ℂ) ^ (-s - 2))
      (Set.Ioi (25 : ℝ)) MeasureTheory.volume := by
    refine hint2_int.mono' ?_ ?_
    · have h1 := (integrableOn_BChi_cpow χ hχ (by rw [hs_re]; norm_num)).aestronglyMeasurable
      have hlog : Measurable (fun x : ℝ => (Real.log x : ℂ)) := Complex.continuous_ofReal.measurable.comp Real.measurable_log
      have heq : (fun x : ℝ => BChi χ x * (Real.log x : ℂ) * (x : ℂ) ^ (-s - 2)) =
          (fun x : ℝ => (BChi χ x * (x : ℂ) ^ (-s - 2)) * (Real.log x : ℂ)) := by funext x; ring
      rw [heq]; exact h1.mul hlog.aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := lt_trans (by norm_num) (Set.mem_Ioi.mp hx)
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Set.mem_Ioi.mp hx])
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hlog_nn, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hre : (-s - 2).re = -5 / 2 := by simp [hs_re]; norm_num
      rw [hre]
      calc ‖BChi χ x‖ * Real.log x * x ^ (-5 / 2 : ℝ) ≤ 1 * Real.log x * x ^ (-5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_BChi_le_one χ hχ x) hlog_nn)
              (Real.rpow_nonneg hx_pos.le _)
        _ = Real.log x * x ^ (-5 / 2 : ℝ) := by ring
  have hint2 : ‖∫ x in Set.Ioi (25 : ℝ), BChi χ x * (Real.log x : ℂ) * (x : ℂ) ^ (-s - 2)‖ ≤
      ∫ x in Set.Ioi (25 : ℝ), Real.log x * x ^ (-5 / 2 : ℝ) := by
    refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
    refine MeasureTheory.integral_mono_ae hint2_B.norm hint2_int ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := lt_trans (by norm_num) (Set.mem_Ioi.mp hx)
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Set.mem_Ioi.mp hx])
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hlog_nn, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (-s - 2).re = -5 / 2 := by simp [hs_re]; norm_num
    rw [hre]
    calc ‖BChi χ x‖ * Real.log x * x ^ (-5 / 2 : ℝ) ≤ 1 * Real.log x * x ^ (-5 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_BChi_le_one χ hχ x) hlog_nn)
            (Real.rpow_nonneg hx_pos.le _)
      _ = Real.log x * x ^ (-5 / 2 : ℝ) := by ring
  have h25_pow : (25 : ℝ) ^ (-3 / 2 : ℝ) = 1 / 125 := by
    rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hval1 : ∫ x in Set.Ioi (25 : ℝ), x ^ (-5 / 2 : ℝ) = 2 / 375 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-5 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 25)]
    rw [show (-5 / 2 : ℝ) + 1 = -3 / 2 by norm_num, h25_pow]; norm_num
  have hval2 : ∫ x in Set.Ioi (25 : ℝ), Real.log x * x ^ (-5 / 2 : ℝ) =
      (2 / 3 * Real.log 25 + 4 / 9) / 125 := by
    set R : ℝ → ℝ := fun x => -((2 / 3 * Real.log x + 4 / 9) * x ^ (-3 / 2 : ℝ))
    have hR_deriv : ∀ x ∈ Set.Ioi (25 : ℝ), HasDerivAt R (Real.log x * x ^ (-5 / 2 : ℝ)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans (by norm_num) (Set.mem_Ioi.mp hx)
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have hd1 : HasDerivAt (fun u : ℝ => 2 / 3 * Real.log u + 4 / 9) (2 / 3 * x⁻¹) x := by
        simpa using ((Real.hasDerivAt_log hx_ne).const_mul (2 / 3 : ℝ)).add_const (4 / 9 : ℝ)
      have hd2 : HasDerivAt (fun u : ℝ => u ^ (-3 / 2 : ℝ)) ((-3 / 2 : ℝ) * x ^ (-5 / 2 : ℝ)) x := by
        have h := Real.hasDerivAt_rpow_const (p := (-3 / 2 : ℝ)) (Or.inl hx_ne)
        simpa only [show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num] using h
      have hprod := (hd1.mul hd2).neg
      have hpow_inv : x⁻¹ * x ^ (-3 / 2 : ℝ) = x ^ (-5 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]; congr 1; norm_num
      have heq : -(2 / 3 * x⁻¹ * x ^ (-3 / 2 : ℝ) + (2 / 3 * Real.log x + 4 / 9) * (-3 / 2 * x ^ (-5 / 2 : ℝ))) =
          Real.log x * x ^ (-5 / 2 : ℝ) := by
        calc -(2 / 3 * x⁻¹ * x ^ (-3 / 2 : ℝ) + (2 / 3 * Real.log x + 4 / 9) * (-3 / 2 * x ^ (-5 / 2 : ℝ)))
            = -(2 / 3 * (x⁻¹ * x ^ (-3 / 2 : ℝ)) + (2 / 3 * Real.log x + 4 / 9) * (-3 / 2 * x ^ (-5 / 2 : ℝ))) := by ring
          _ = -(2 / 3 * x ^ (-5 / 2 : ℝ) + (2 / 3 * Real.log x + 4 / 9) * (-3 / 2 * x ^ (-5 / 2 : ℝ))) := by rw [hpow_inv]
          _ = Real.log x * x ^ (-5 / 2 : ℝ) := by ring
      exact heq ▸ hprod
    have hR_lim : Filter.Tendsto R Filter.atTop (nhds 0) := by
      have hlim_neg : Filter.Tendsto (fun x : ℝ => (2 / 3 * Real.log x + 4 / 9) * x ^ (-3 / 2 : ℝ)) Filter.atTop (nhds 0) := by
        have hupper : Filter.Tendsto (fun x : ℝ => (4 / 3 : ℝ) * x ^ (-1 : ℝ) + (4 / 9 : ℝ) * x ^ (-3 / 2 : ℝ))
            Filter.atTop (nhds 0) := by
          have h1 := (tendsto_const_nhds (x := (4 / 3 : ℝ))).mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1))
          have h2 := (tendsto_const_nhds (x := (4 / 9 : ℝ))).mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2))
          have h32 : (-(3 / 2 : ℝ)) = (-3 / 2 : ℝ) := by norm_num
          simpa only [mul_zero, add_zero, h32] using h1.add h2
        refine squeeze_zero' ?_ ?_ hupper
        · filter_upwards [Filter.eventually_ge_atTop (25 : ℝ)] with x hx
          exact mul_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]) (Real.rpow_nonneg (by linarith) _)
        · filter_upwards [Filter.eventually_ge_atTop (25 : ℝ)] with x hx
          have hx_pos : 0 < x := by linarith
          have hlog_le : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)
            have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx_pos.le]; ring
            rw [Real.sqrt_eq_rpow] at h1 h2; linarith
          have hpow_mul : x ^ (1 / 2 : ℝ) * x ^ (-3 / 2 : ℝ) = x ^ (-1 : ℝ) := by
            rw [← Real.rpow_add hx_pos]; congr 1; norm_num
          calc (2 / 3 * Real.log x + 4 / 9) * x ^ (-3 / 2 : ℝ)
              ≤ (2 / 3 * (2 * x ^ (1 / 2 : ℝ)) + 4 / 9) * x ^ (-3 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx_pos.le _)
            _ = 4 / 3 * (x ^ (1 / 2 : ℝ) * x ^ (-3 / 2 : ℝ)) + 4 / 9 * x ^ (-3 / 2 : ℝ) := by ring
            _ = 4 / 3 * x ^ (-1 : ℝ) + 4 / 9 * x ^ (-3 / 2 : ℝ) := by rw [hpow_mul]
      simpa [R] using hlim_neg.neg
    have hR_cont : ContinuousAt R 25 := by
      have h25_pos : (0 : ℝ) < 25 := by norm_num
      have h25_ne : (25 : ℝ) ≠ 0 := by norm_num
      have hd1 : HasDerivAt (fun u : ℝ => 2 / 3 * Real.log u + 4 / 9) (2 / 3 * (25 : ℝ)⁻¹) 25 := by
        simpa using ((Real.hasDerivAt_log h25_ne).const_mul (2 / 3 : ℝ)).add_const (4 / 9 : ℝ)
      have hd2 := Real.hasDerivAt_rpow_const (x := (25 : ℝ)) (p := (-3 / 2 : ℝ)) (Or.inl h25_ne)
      exact (hd1.mul hd2).neg.continuousAt
    have hIoi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hR_cont.continuousWithinAt hR_deriv hint2_int hR_lim
    rw [hIoi]
    dsimp only [R]
    rw [h25_pow]; ring
  have hlog25_le : Real.log (25 : ℝ) ≤ 322 / 100 := by
    have h : Real.log (25 : ℝ) = 2 * Real.log 5 := by
      rw [show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
    linarith [log5_le]
  unfold LRem25'
  calc ‖(2 * s + 1) * (∫ x in Set.Ioi (25 : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2)) -
        s * (s + 1) * (∫ x in Set.Ioi (25 : ℝ), BChi χ x * (Real.log x : ℂ) * (x : ℂ) ^ (-s - 2))‖
      ≤ ‖(2 * s + 1) * (∫ x in Set.Ioi (25 : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2))‖ +
        ‖s * (s + 1) * (∫ x in Set.Ioi (25 : ℝ), BChi χ x * (Real.log x : ℂ) * (x : ℂ) ^ (-s - 2))‖ := norm_sub_le _ _
    _ = ‖2 * s + 1‖ * ‖∫ x in Set.Ioi (25 : ℝ), BChi χ x * (x : ℂ) ^ (-s - 2)‖ +
        ‖s * (s + 1)‖ * ‖∫ x in Set.Ioi (25 : ℝ), BChi χ x * (Real.log x : ℂ) * (x : ℂ) ^ (-s - 2)‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ (717 / 100) * (2 / 375) + (1303 / 100) * ((2 / 3 * Real.log 25 + 4 / 9) / 125) := by
        rw [hval1] at hint1; rw [hval2] at hint2
        exact add_le_add
          (mul_le_mul hn_2s1 hint1 (norm_nonneg _) (by norm_num))
          (mul_le_mul hn_ss1 hint2 (norm_nonneg _) (by norm_num))
    _ ≤ 31 / 100 := by nlinarith

/-! ### Section 4: Vertical Lipschitz Bound on `LMain25'` -/

noncomputable def LMain25'' (χ : DirichletCharacter ℂ 5) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc (2 : ℕ) 25, χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ) ^ 2 * (n : ℂ) ^ (-s)) +
  cChi χ * (Real.log (25 : ℝ) : ℂ) ^ 2 * (25 : ℂ) ^ (-s)

lemma hasDerivAt_LMain25' (χ : DirichletCharacter ℂ 5) (s : ℂ) :
    HasDerivAt (LMain25' χ) (LMain25'' χ s) s := by
  have hsum : HasDerivAt (fun z : ℂ => ∑ n ∈ Finset.Icc (2 : ℕ) 25, χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-z))
      (∑ n ∈ Finset.Icc (2 : ℕ) 25, (χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ)) * (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s))) s := by
    have h := HasDerivAt.fun_sum (u := Finset.Icc (2 : ℕ) 25) fun n hn =>
      (hasDerivAt_nat_cpow_neg n (by have := (Finset.mem_Icc.mp hn).1; omega) s).const_mul (χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ))
    simpa only [mul_assoc] using h
  have h25 : HasDerivAt (fun z : ℂ => (cChi χ * (Real.log (25 : ℝ) : ℂ)) * (25 : ℂ) ^ (-z))
      ((cChi χ * (Real.log (25 : ℝ) : ℂ)) * (-(Real.log (25 : ℝ) : ℂ) * (25 : ℂ) ^ (-s))) s := by
    have h := (hasDerivAt_nat_cpow_neg 25 (by norm_num) s).const_mul (cChi χ * (Real.log (25 : ℝ) : ℂ))
    simpa only [Nat.cast_ofNat] using h
  have hall := hsum.fun_neg.fun_sub h25
  have heq : -(∑ n ∈ Finset.Icc (2 : ℕ) 25, (χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ)) * (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s))) -
      (cChi χ * (Real.log (25 : ℝ) : ℂ)) * (-(Real.log (25 : ℝ) : ℂ) * (25 : ℂ) ^ (-s)) = LMain25'' χ s := by
    unfold LMain25''
    have hpos : -(∑ n ∈ Finset.Icc (2 : ℕ) 25, (χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ)) * (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s))) =
        ∑ n ∈ Finset.Icc (2 : ℕ) 25, χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ) ^ 2 * (n : ℂ) ^ (-s) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro n _; ring
    rw [hpos]; ring
  have hfun : (fun z : ℂ => -(∑ n ∈ Finset.Icc (2 : ℕ) 25, χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) -
      (cChi χ * (Real.log (25 : ℝ) : ℂ)) * (25 : ℂ) ^ (-z)) = LMain25' χ := by
    funext z; unfold LMain25'; ring
  rw [hfun] at hall
  exact heq ▸ hall

lemma norm_nat_cpow_half_im (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))‖ = (Real.sqrt (n : ℝ))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
  have hre : (-(1 / 2 + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by simp
  rw [hre, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]

lemma LMain25''_norm_le (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) (t : ℝ) :
    ‖LMain25'' χ (1 / 2 + (t : ℂ) * Complex.I)‖ ≤ 34 := by
  set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hzero5 : ∀ n ∈ Finset.Icc (2 : ℕ) 25, n % 5 = 0 → χ (n : ZMod 5) = 0 := by
    intro n _ h5
    rw [← ZMod.natCast_mod n 5, h5, Nat.cast_zero]; exact chi5_zero χ
  have hsplit : ∑ n ∈ Finset.Icc (2 : ℕ) 25, χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ) ^ 2 * (n : ℂ) ^ (-s) =
      ∑ n ∈ (Finset.Icc (2 : ℕ) 25).filter (fun n => n % 5 ≠ 0),
        χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ) ^ 2 * (n : ℂ) ^ (-s) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    split_ifs with h
    · rfl
    · push Not at h; rw [hzero5 n hn h, zero_mul, zero_mul]
  have hset : insert 25 ((Finset.Icc (2 : ℕ) 25).filter (fun n => n % 5 ≠ 0)) = lipList.toFinset := by
    decide
  have h25_notmem : (25 : ℕ) ∉ (Finset.Icc (2 : ℕ) 25).filter (fun n => n % 5 ≠ 0) := by decide
  unfold LMain25''
  rw [hsplit]
  calc ‖(∑ n ∈ (Finset.Icc (2 : ℕ) 25).filter (fun n => n % 5 ≠ 0),
          χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ) ^ 2 * (n : ℂ) ^ (-s)) +
        cChi χ * (Real.log (25 : ℝ) : ℂ) ^ 2 * (25 : ℂ) ^ (-s)‖
      ≤ ‖∑ n ∈ (Finset.Icc (2 : ℕ) 25).filter (fun n => n % 5 ≠ 0),
          χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ) ^ 2 * (n : ℂ) ^ (-s)‖ +
        ‖cChi χ * (Real.log (25 : ℝ) : ℂ) ^ 2 * (25 : ℂ) ^ (-s)‖ := norm_add_le _ _
    _ ≤ (∑ n ∈ (Finset.Icc (2 : ℕ) 25).filter (fun n => n % 5 ≠ 0),
          (Real.sqrt (n : ℝ))⁻¹ * (Real.log (n : ℝ)) ^ 2) +
        (Real.sqrt ((25 : ℕ) : ℝ))⁻¹ * (Real.log ((25 : ℕ) : ℝ)) ^ 2 := by
        refine add_le_add ?_ ?_
        · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_)
          have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hlog_nn, norm_nat_cpow_half_im n hn1 t]
          calc ‖χ (n : ZMod 5)‖ * (Real.log (n : ℝ)) ^ 2 * (Real.sqrt (n : ℝ))⁻¹
              ≤ 1 * (Real.log (n : ℝ)) ^ 2 * (Real.sqrt (n : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (sq_nonneg _)) (by positivity)
            _ = (Real.sqrt (n : ℝ))⁻¹ * (Real.log (n : ℝ)) ^ 2 := by ring
        · have hlog_nn : 0 ≤ Real.log (25 : ℝ) := Real.log_nonneg (by norm_num)
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hlog_nn]
          have hpow := norm_nat_cpow_half_im 25 (by norm_num) t
          simp only [Nat.cast_ofNat] at hpow ⊢
          rw [hpow]
          calc ‖cChi χ‖ * (Real.log 25) ^ 2 * (Real.sqrt 25)⁻¹
              ≤ 1 * (Real.log 25) ^ 2 * (Real.sqrt 25)⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (norm_cChi_le_one χ hχ) (sq_nonneg _)) (by positivity)
            _ = (Real.sqrt 25)⁻¹ * (Real.log 25) ^ 2 := by ring
    _ = ∑ n ∈ lipList.toFinset, (Real.sqrt (n : ℝ))⁻¹ * (Real.log (n : ℝ)) ^ 2 := by
        rw [← hset, Finset.sum_insert h25_notmem]; ring
    _ ≤ 34 := lipSum_le_34

lemma LMain25'_lipschitz (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) (t₁ t₂ : ℝ) :
    ‖LMain25' χ (1 / 2 + (t₁ : ℂ) * Complex.I) - LMain25' χ (1 / 2 + (t₂ : ℂ) * Complex.I)‖ ≤
      34 * |t₁ - t₂| := by
  set g : ℝ → ℂ := fun u => LMain25' χ (1 / 2 + (u : ℂ) * Complex.I)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (Complex.I * LMain25'' χ (1 / 2 + (u : ℂ) * Complex.I)) u := by
    intro u
    have hline : HasDerivAt (fun v : ℝ => (1 / 2 : ℂ) + (v : ℂ) * Complex.I) Complex.I u := by
      have h := (hasDerivAt_const u (1 / 2 : ℂ)).fun_add (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I)
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, zero_add, one_mul] using h
    have hf1 : HasFDerivAt (LMain25' χ)
        ((ContinuousLinearMap.toSpanSingleton ℂ (LMain25'' χ (1 / 2 + (u : ℂ) * Complex.I))).restrictScalars ℝ)
        (1 / 2 + (u : ℂ) * Complex.I) :=
      (hasDerivAt_LMain25' χ (1 / 2 + (u : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ
    have hcomp := hf1.comp_hasDerivAt u hline
    have hcomp' : HasDerivAt g
        ((ContinuousLinearMap.toSpanSingleton ℂ (LMain25'' χ (1 / 2 + (u : ℂ) * Complex.I))).restrictScalars ℝ Complex.I) u :=
      hcomp
    have heq : (ContinuousLinearMap.toSpanSingleton ℂ (LMain25'' χ (1 / 2 + (u : ℂ) * Complex.I))).restrictScalars ℝ Complex.I =
        Complex.I * LMain25'' χ (1 / 2 + (u : ℂ) * Complex.I) := by
      rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact heq ▸ hcomp'
  have hg_bound : ∀ u ∈ Set.univ, ‖deriv g u‖ ≤ 34 := by
    intro u _
    rw [(hg_deriv u).deriv, norm_mul, Complex.norm_I, one_mul]
    exact LMain25''_norm_le χ hχ u
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ => (hg_deriv u).differentiableAt) hg_bound
    convex_univ (Set.mem_univ t₂) (Set.mem_univ t₁)
  simpa only [g, Real.norm_eq_abs] using hlip

/-! ### Section 5: Kernel-Verified 96-Point Grid Certificate -/

def cpowTermIv (n : ℕ) (cs : Iv × Iv) : Iv × Iv :=
  let w := (invSqrtIv25 n).mul (logIv25 n)
  (w.mul cs.1, (w.mul cs.2).neg)

def cAdd (a b : Iv × Iv) : Iv × Iv := (a.1.add b.1, a.2.add b.2)

def evalAll3 (tIv : Iv) : (Iv × Iv) × (Iv × Iv) × (Iv × Iv) :=
  let cs2  := cosSin8 (tIv.mul (logIv25 2))
  let cs3  := cosSin8 (tIv.mul (logIv25 3))
  let cs5  := cosSin8 (tIv.mul (logIv25 5))
  let cs7  := cosSin8 (tIv.mul (logIv25 7))
  let cs11 := cosSin8 (tIv.mul (logIv25 11))
  let cs13 := cosSin8 (tIv.mul (logIv25 13))
  let cs17 := cosSin8 (tIv.mul (logIv25 17))
  let cs19 := cosSin8 (tIv.mul (logIv25 19))
  let cs23 := cosSin8 (tIv.mul (logIv25 23))
  let cs4  := doubleCS cs2
  let cs6  := mulCS cs2 cs3
  let cs8  := mulCS cs4 cs2
  let cs9  := doubleCS cs3
  let cs12 := mulCS cs4 cs3
  let cs14 := mulCS cs2 cs7
  let cs16 := doubleCS cs4
  let cs18 := mulCS cs2 cs9
  let cs21 := mulCS cs3 cs7
  let cs22 := mulCS cs2 cs11
  let cs24 := mulCS cs8 cs3
  let cs25 := doubleCS cs5
  let A1 := cAdd (cAdd (cAdd (cpowTermIv 6 cs6) (cpowTermIv 11 cs11)) (cpowTermIv 16 cs16)) (cpowTermIv 21 cs21)
  let A2 := cAdd (cAdd (cAdd (cAdd (cpowTermIv 2 cs2) (cpowTermIv 7 cs7)) (cpowTermIv 12 cs12)) (cpowTermIv 17 cs17)) (cpowTermIv 22 cs22)
  let A3 := cAdd (cAdd (cAdd (cAdd (cpowTermIv 3 cs3) (cpowTermIv 8 cs8)) (cpowTermIv 13 cs13)) (cpowTermIv 18 cs18)) (cpowTermIv 23 cs23)
  let A4 := cAdd (cAdd (cAdd (cAdd (cpowTermIv 4 cs4) (cpowTermIv 9 cs9)) (cpowTermIv 14 cs14)) (cpowTermIv 19 cs19)) (cpowTermIv 24 cs24)
  let B25 := cpowTermIv 25 cs25
  -- chi2: chi(2) = -1, c = 0 => -A1 + A2 + A3 - A4
  let m2 := (((A2.1.add A3.1).sub A1.1).sub A4.1, ((A2.2.add A3.2).sub A1.2).sub A4.2)
  -- chi1: chi(2) = I, c = (3+I)/5 => -A1 - I*A2 + I*A3 + A4 - ((3+I)/5)*B25
  let c1Re := (B25.2.sub (B25.1.mulInt 3)).divNat 5
  let c1Im := (B25.1.add (B25.2.mulInt 3)).neg.divNat 5
  let m1 := ((((A4.1.sub A1.1).add A2.2).sub A3.2).add c1Re,
             (((A4.2.sub A1.2).sub A2.1).add A3.1).add c1Im)
  -- chi3: chi(2) = -I, c = (3-I)/5 => -A1 + I*A2 - I*A3 + A4 - ((3-I)/5)*B25
  let c3Re := ((B25.1.mulInt 3).add B25.2).neg.divNat 5
  let c3Im := (B25.1.sub (B25.2.mulInt 3)).divNat 5
  let m3 := ((((A4.1.sub A1.1).sub A2.2).add A3.2).add c3Re,
             (((A4.2.sub A1.2).add A2.1).sub A3.1).add c3Im)
  (m1, m2, m3)

def B_bound : ℤ := 1310720  -- 5/4 * D

def checkNormLe (z : Iv × Iv) : Bool :=
  let rx := z.1.maxAbs
  let ix := z.2.maxAbs
  decide (rx * rx + ix * ix ≤ B_bound * B_bound)

def redOkForPrimes (tIv : Iv) : Bool :=
  primeList.all fun p =>
    let r := redTheta (tIv.mul (logIv25 p))
    decide (-4 * (D : ℤ) ≤ r.lo ∧ r.hi ≤ 4 * (D : ℤ))

def gridPt (j : ℕ) : Iv :=
  Iv.pt ((D : ℤ) + (2 * (j : ℤ) + 1) * 13 * 1024)

def checkGrid96 : Bool :=
  (List.range 96).all fun j =>
    let tIv := gridPt j
    let res := evalAll3 tIv
    redOkForPrimes tIv && checkNormLe res.1 && checkNormLe res.2.1 && checkNormLe res.2.2

lemma checkGrid96_ok : checkGrid96 = true := by decide +kernel

lemma cpow_nat_half_im (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) =
      ((Real.sqrt (n : ℝ))⁻¹ : ℝ) * ((Real.cos (t * Real.log (n : ℝ)) : ℂ) -
        (Real.sin (t * Real.log (n : ℝ)) : ℂ) * Complex.I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
  rw [Complex.cpow_def_of_ne_zero hn_ne]
  have hlogC : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [hlogC]
  have harg : (Real.log (n : ℝ) : ℂ) * -(1 / 2 + (t : ℂ) * Complex.I) =
      ((-(Real.log (n : ℝ) / 2) : ℝ) : ℂ) + ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
  have hexp_re : Real.exp (-(Real.log (n : ℝ) / 2)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]
    congr 2; ring
  rw [hexp_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

lemma norm_le_of_checkNormLe {z : Iv × Iv} {w : ℂ}
    (hre : z.1.Mem w.re) (him : z.2.Mem w.im) (hok : checkNormLe z = true) :
    ‖w‖ ≤ 5 / 4 := by
  have hle : z.1.maxAbs * z.1.maxAbs + z.2.maxAbs * z.2.maxAbs ≤ B_bound * B_bound :=
    of_decide_eq_true hok
  have hcast : ((z.1.maxAbs : ℝ) * (z.1.maxAbs : ℝ)) + ((z.2.maxAbs : ℝ) * (z.2.maxAbs : ℝ)) ≤
      (B_bound : ℝ) * (B_bound : ℝ) := by exact_mod_cast hle
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hD2 : (0 : ℝ) < (D : ℝ) * (D : ℝ) := mul_pos hD hD
  have hre_abs := hre.abs_le_maxAbs
  have him_abs := him.abs_le_maxAbs
  have hre_sq : w.re * w.re ≤ ((z.1.maxAbs : ℝ) / (D : ℝ)) * ((z.1.maxAbs : ℝ) / (D : ℝ)) := by
    have h1 := mul_le_mul hre_abs hre_abs (abs_nonneg _) (le_trans (abs_nonneg _) hre_abs)
    simpa only [← sq, sq_abs] using h1
  have him_sq : w.im * w.im ≤ ((z.2.maxAbs : ℝ) / (D : ℝ)) * ((z.2.maxAbs : ℝ) / (D : ℝ)) := by
    have h1 := mul_le_mul him_abs him_abs (abs_nonneg _) (le_trans (abs_nonneg _) him_abs)
    simpa only [← sq, sq_abs] using h1
  have hB : (B_bound : ℝ) / (D : ℝ) = 5 / 4 := by norm_num [B_bound, D]
  have hsq : ‖w‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    calc w.re * w.re + w.im * w.im
        ≤ ((z.1.maxAbs : ℝ) / (D : ℝ)) * ((z.1.maxAbs : ℝ) / (D : ℝ)) +
          ((z.2.maxAbs : ℝ) / (D : ℝ)) * ((z.2.maxAbs : ℝ) / (D : ℝ)) := add_le_add hre_sq him_sq
      _ = ((z.1.maxAbs : ℝ) * (z.1.maxAbs : ℝ) + (z.2.maxAbs : ℝ) * (z.2.maxAbs : ℝ)) / ((D : ℝ) * (D : ℝ)) := by ring
      _ ≤ ((B_bound : ℝ) * (B_bound : ℝ)) / ((D : ℝ) * (D : ℝ)) := div_le_div_of_nonneg_right hcast hD2.le
      _ = ((B_bound : ℝ) / (D : ℝ)) ^ 2 := by ring
      _ = (5 / 4 : ℝ) ^ 2 := by rw [hB]
  nlinarith [norm_nonneg w]

lemma evalAll3_norm_le (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) {j : ℕ} (hj : j < 96) :
    ‖LMain25' χ (1 / 2 + (((1 : ℝ) + (2 * (j : ℝ) + 1) * 13 / 1024 : ℝ) : ℂ) * Complex.I)‖ ≤ 5 / 4 := by
  have hall := List.all_eq_true.mp checkGrid96_ok j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨hred, hok1⟩, hok2⟩, hok3⟩
  set tIv := gridPt j
  set t : ℝ := 1 + (2 * (j : ℝ) + 1) * 13 / 1024
  have ht : tIv.Mem t := by
    have hval : (((D : ℤ) + (2 * (j : ℤ) + 1) * 13 * 1024 : ℤ) : ℝ) / (D : ℝ) = t := by
      dsimp only [t]; push_cast [D]; ring
    rw [← hval]; exact Iv.pt_mem _
  have hcs_prime : ∀ p ∈ primeList,
      (cosSin8 (tIv.mul (logIv25 p))).1.Mem (Real.cos (t * Real.log (p : ℝ))) ∧
      (cosSin8 (tIv.mul (logIv25 p))).2.Mem (Real.sin (t * Real.log (p : ℝ))) := by
    intro p hp
    have hr := List.all_eq_true.mp hred p hp
    simp only [decide_eq_true_eq] at hr
    have hp1 : 1 ≤ p ∧ p ≤ 25 := by simp [primeList] at hp; omega
    exact cosSin8_mem (ht.mul_mem (logIv25_mem hp1.1 hp1.2)) hr.1 hr.2
  have hcs2  := hcs_prime 2  (by decide)
  have hcs3  := hcs_prime 3  (by decide)
  have hcs5  := hcs_prime 5  (by decide)
  have hcs7  := hcs_prime 7  (by decide)
  have hcs11 := hcs_prime 11 (by decide)
  have hcs13 := hcs_prime 13 (by decide)
  have hcs17 := hcs_prime 17 (by decide)
  have hcs19 := hcs_prime 19 (by decide)
  have hcs23 := hcs_prime 23 (by decide)
  have hmul_cs : ∀ {a b c : ℕ} {ca cb : Iv × Iv}, 0 < a → 0 < b → a * b = c →
      (ca.1.Mem (Real.cos (t * Real.log (a : ℝ))) ∧ ca.2.Mem (Real.sin (t * Real.log (a : ℝ)))) →
      (cb.1.Mem (Real.cos (t * Real.log (b : ℝ))) ∧ cb.2.Mem (Real.sin (t * Real.log (b : ℝ)))) →
      (mulCS ca cb).1.Mem (Real.cos (t * Real.log (c : ℝ))) ∧
      (mulCS ca cb).2.Mem (Real.sin (t * Real.log (c : ℝ))) := by
    intro a b c ca cb ha hb hc hca hcb
    have heq : t * Real.log (a : ℝ) + t * Real.log (b : ℝ) = t * Real.log (c : ℝ) := by
      rw [← hc, Nat.cast_mul, Real.log_mul (by exact_mod_cast (ne_of_gt ha)) (by exact_mod_cast (ne_of_gt hb))]; ring
    simpa only [heq] using mulCS_mem hca hcb
  have hsq_cs : ∀ {a c : ℕ} {ca : Iv × Iv}, 0 < a → a * a = c →
      (ca.1.Mem (Real.cos (t * Real.log (a : ℝ))) ∧ ca.2.Mem (Real.sin (t * Real.log (a : ℝ)))) →
      (doubleCS ca).1.Mem (Real.cos (t * Real.log (c : ℝ))) ∧
      (doubleCS ca).2.Mem (Real.sin (t * Real.log (c : ℝ))) := by
    intro a c ca ha hc hca
    have heq : 2 * (t * Real.log (a : ℝ)) = t * Real.log (c : ℝ) := by
      rw [← hc, Nat.cast_mul, Real.log_mul (by exact_mod_cast (ne_of_gt ha)) (by exact_mod_cast (ne_of_gt ha))]; ring
    simpa only [heq] using doubleCS_mem hca
  have hcs4  := hsq_cs  (a := 2) (c := 4)  (by norm_num) (by norm_num) hcs2
  have hcs6  := hmul_cs (a := 2) (b := 3)  (c := 6)  (by norm_num) (by norm_num) (by norm_num) hcs2 hcs3
  have hcs8  := hmul_cs (a := 4) (b := 2)  (c := 8)  (by norm_num) (by norm_num) (by norm_num) hcs4 hcs2
  have hcs9  := hsq_cs  (a := 3) (c := 9)  (by norm_num) (by norm_num) hcs3
  have hcs12 := hmul_cs (a := 4) (b := 3)  (c := 12) (by norm_num) (by norm_num) (by norm_num) hcs4 hcs3
  have hcs14 := hmul_cs (a := 2) (b := 7)  (c := 14) (by norm_num) (by norm_num) (by norm_num) hcs2 hcs7
  have hcs16 := hsq_cs  (a := 4) (c := 16) (by norm_num) (by norm_num) hcs4
  have hcs18 := hmul_cs (a := 2) (b := 9)  (c := 18) (by norm_num) (by norm_num) (by norm_num) hcs2 hcs9
  have hcs21 := hmul_cs (a := 3) (b := 7)  (c := 21) (by norm_num) (by norm_num) (by norm_num) hcs3 hcs7
  have hcs22 := hmul_cs (a := 2) (b := 11) (c := 22) (by norm_num) (by norm_num) (by norm_num) hcs2 hcs11
  have hcs24 := hmul_cs (a := 8) (b := 3)  (c := 24) (by norm_num) (by norm_num) (by norm_num) hcs8 hcs3
  have hcs25 := hsq_cs  (a := 5) (c := 25) (by norm_num) (by norm_num) hcs5
  set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  set T : ℕ → ℂ := fun n => (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)
  have hT_mem : ∀ (n : ℕ) (cs : Iv × Iv), 1 ≤ n → n ≤ 25 →
      cs.1.Mem (Real.cos (t * Real.log (n : ℝ))) ∧ cs.2.Mem (Real.sin (t * Real.log (n : ℝ))) →
      (cpowTermIv n cs).1.Mem (T n).re ∧ (cpowTermIv n cs).2.Mem (T n).im := by
    intro n cs hn1 hn25 hcs
    have hre_eq : (T n).re = ((Real.sqrt (n : ℝ))⁻¹ * Real.log (n : ℝ)) * Real.cos (t * Real.log (n : ℝ)) := by
      dsimp only [T]; rw [cpow_nat_half_im n hn1 t]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him_eq : (T n).im = -(((Real.sqrt (n : ℝ))⁻¹ * Real.log (n : ℝ)) * Real.sin (t * Real.log (n : ℝ))) := by
      dsimp only [T]; rw [cpow_nat_half_im n hn1 t]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hw := (invSqrtIv25_mem hn1 hn25).mul_mem (logIv25_mem hn1 hn25)
    unfold cpowTermIv
    rw [hre_eq, him_eq]
    exact ⟨hw.mul_mem hcs.1, (hw.mul_mem hcs.2).neg_mem⟩
  have hT2  := hT_mem 2  _ (by norm_num) (by norm_num) (by simpa using hcs2)
  have hT3  := hT_mem 3  _ (by norm_num) (by norm_num) (by simpa using hcs3)
  have hT4  := hT_mem 4  _ (by norm_num) (by norm_num) (by simpa using hcs4)
  have hT6  := hT_mem 6  _ (by norm_num) (by norm_num) (by simpa using hcs6)
  have hT7  := hT_mem 7  _ (by norm_num) (by norm_num) (by simpa using hcs7)
  have hT8  := hT_mem 8  _ (by norm_num) (by norm_num) (by simpa using hcs8)
  have hT9  := hT_mem 9  _ (by norm_num) (by norm_num) (by simpa using hcs9)
  have hT11 := hT_mem 11 _ (by norm_num) (by norm_num) (by simpa using hcs11)
  have hT12 := hT_mem 12 _ (by norm_num) (by norm_num) (by simpa using hcs12)
  have hT13 := hT_mem 13 _ (by norm_num) (by norm_num) (by simpa using hcs13)
  have hT14 := hT_mem 14 _ (by norm_num) (by norm_num) (by simpa using hcs14)
  have hT16 := hT_mem 16 _ (by norm_num) (by norm_num) (by simpa using hcs16)
  have hT17 := hT_mem 17 _ (by norm_num) (by norm_num) (by simpa using hcs17)
  have hT18 := hT_mem 18 _ (by norm_num) (by norm_num) (by simpa using hcs18)
  have hT19 := hT_mem 19 _ (by norm_num) (by norm_num) (by simpa using hcs19)
  have hT21 := hT_mem 21 _ (by norm_num) (by norm_num) (by simpa using hcs21)
  have hT22 := hT_mem 22 _ (by norm_num) (by norm_num) (by simpa using hcs22)
  have hT23 := hT_mem 23 _ (by norm_num) (by norm_num) (by simpa using hcs23)
  have hT24 := hT_mem 24 _ (by norm_num) (by norm_num) (by simpa using hcs24)
  have hT25 := hT_mem 25 _ (by norm_num) (by norm_num) (by simpa using hcs25)
  have hcAdd_mem : ∀ {p q : Iv × Iv} {u v : ℂ},
      (p.1.Mem u.re ∧ p.2.Mem u.im) → (q.1.Mem v.re ∧ q.2.Mem v.im) →
      (cAdd p q).1.Mem (u + v).re ∧ (cAdd p q).2.Mem (u + v).im :=
    fun hu hv => ⟨by rw [Complex.add_re]; exact hu.1.add_mem hv.1, by rw [Complex.add_im]; exact hu.2.add_mem hv.2⟩
  set zA1 : ℂ := T 6 + T 11 + T 16 + T 21
  set zA2 : ℂ := T 2 + T 7 + T 12 + T 17 + T 22
  set zA3 : ℂ := T 3 + T 8 + T 13 + T 18 + T 23
  set zA4 : ℂ := T 4 + T 9 + T 14 + T 19 + T 24
  set zB25 : ℂ := T 25
  have hA1 := hcAdd_mem (hcAdd_mem (hcAdd_mem hT6 hT11) hT16) hT21
  have hA2 := hcAdd_mem (hcAdd_mem (hcAdd_mem (hcAdd_mem hT2 hT7) hT12) hT17) hT22
  have hA3 := hcAdd_mem (hcAdd_mem (hcAdd_mem (hcAdd_mem hT3 hT8) hT13) hT18) hT23
  have hA4 := hcAdd_mem (hcAdd_mem (hcAdd_mem (hcAdd_mem hT4 hT9) hT14) hT19) hT24
  have hLMain_expand : LMain25' χ s =
      -(χ (1 : ZMod 5) * zA1 + χ (2 : ZMod 5) * zA2 + χ (3 : ZMod 5) * zA3 + χ (4 : ZMod 5) * zA4) -
      cChi χ * zB25 := by
    have hIcc : Finset.Icc (2 : ℕ) 25 = (Finset.range 24).map ⟨(· + 2), add_left_injective 2⟩ := by decide
    have h0 := chi5_zero χ
    have hsum_r : ∑ n ∈ Finset.Icc (2 : ℕ) 25, χ (n : ZMod 5) * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
        ∑ k ∈ Finset.range 24, χ ((k + 2 : ℕ) : ZMod 5) * (Real.log ((k + 2 : ℕ) : ℝ) : ℂ) * ((k + 2 : ℕ) : ℂ) ^ (-s) := by
      rw [hIcc, Finset.sum_map]; rfl
    unfold LMain25'
    rw [hsum_r]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd]
    have h5  : χ (5 : ZMod 5)  = 0 := by rw [show (5 : ZMod 5) = 0 by decide]; exact h0
    have h10 : χ (10 : ZMod 5) = 0 := by rw [show (10 : ZMod 5) = 0 by decide]; exact h0
    have h15 : χ (15 : ZMod 5) = 0 := by rw [show (15 : ZMod 5) = 0 by decide]; exact h0
    have h20 : χ (20 : ZMod 5) = 0 := by rw [show (20 : ZMod 5) = 0 by decide]; exact h0
    have h25 : χ (25 : ZMod 5) = 0 := by rw [show (25 : ZMod 5) = 0 by decide]; exact h0
    have h6  : χ (6 : ZMod 5)  = χ (1 : ZMod 5) := by rw [show (6 : ZMod 5) = 1 by decide]
    have h11 : χ (11 : ZMod 5) = χ (1 : ZMod 5) := by rw [show (11 : ZMod 5) = 1 by decide]
    have h16 : χ (16 : ZMod 5) = χ (1 : ZMod 5) := by rw [show (16 : ZMod 5) = 1 by decide]
    have h21 : χ (21 : ZMod 5) = χ (1 : ZMod 5) := by rw [show (21 : ZMod 5) = 1 by decide]
    have h7  : χ (7 : ZMod 5)  = χ (2 : ZMod 5) := by rw [show (7 : ZMod 5) = 2 by decide]
    have h12 : χ (12 : ZMod 5) = χ (2 : ZMod 5) := by rw [show (12 : ZMod 5) = 2 by decide]
    have h17 : χ (17 : ZMod 5) = χ (2 : ZMod 5) := by rw [show (17 : ZMod 5) = 2 by decide]
    have h22 : χ (22 : ZMod 5) = χ (2 : ZMod 5) := by rw [show (22 : ZMod 5) = 2 by decide]
    have h8  : χ (8 : ZMod 5)  = χ (3 : ZMod 5) := by rw [show (8 : ZMod 5) = 3 by decide]
    have h13 : χ (13 : ZMod 5) = χ (3 : ZMod 5) := by rw [show (13 : ZMod 5) = 3 by decide]
    have h18 : χ (18 : ZMod 5) = χ (3 : ZMod 5) := by rw [show (18 : ZMod 5) = 3 by decide]
    have h23 : χ (23 : ZMod 5) = χ (3 : ZMod 5) := by rw [show (23 : ZMod 5) = 3 by decide]
    have h9  : χ (9 : ZMod 5)  = χ (4 : ZMod 5) := by rw [show (9 : ZMod 5) = 4 by decide]
    have h14 : χ (14 : ZMod 5) = χ (4 : ZMod 5) := by rw [show (14 : ZMod 5) = 4 by decide]
    have h19 : χ (19 : ZMod 5) = χ (4 : ZMod 5) := by rw [show (19 : ZMod 5) = 4 by decide]
    have h24 : χ (24 : ZMod 5) = χ (4 : ZMod 5) := by rw [show (24 : ZMod 5) = 4 by decide]
    dsimp only [zA1, zA2, zA3, zA4, zB25, T]
    simp only [Nat.cast_ofNat]
    rw [h5, h10, h15, h20, h25, h6, h11, h16, h21, h7, h12, h17, h22, h8, h13, h18, h23,
      h9, h14, h19, h24]
    ring
  rcases chi5_vals_of_two χ with ⟨h1, h3, h4⟩
  rcases cChi_vals χ hχ with ⟨hc1, hc2, hc3⟩
  rcases chi5_cases χ hχ with h2 | h2 | h2
  · have hval : LMain25' χ s = -zA1 + zA2 + zA3 - zA4 := by
      rw [hLMain_expand, h1, h3, h4, h2, hc1 h2]; ring
    have hre : (evalAll3 tIv).2.1.1.Mem (LMain25' χ s).re := by
      rw [hval]
      have heq : (-zA1 + zA2 + zA3 - zA4).re = zA2.re + zA3.re - zA1.re - zA4.re := by simp; ring
      rw [heq]; exact ((hA2.1.add_mem hA3.1).sub_mem hA1.1).sub_mem hA4.1
    have him : (evalAll3 tIv).2.1.2.Mem (LMain25' χ s).im := by
      rw [hval]
      have heq : (-zA1 + zA2 + zA3 - zA4).im = zA2.im + zA3.im - zA1.im - zA4.im := by simp; ring
      rw [heq]; exact ((hA2.2.add_mem hA3.2).sub_mem hA1.2).sub_mem hA4.2
    exact norm_le_of_checkNormLe hre him hok2
  · have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hval : LMain25' χ s = -zA1 - Complex.I * zA2 + Complex.I * zA3 + zA4 - ((3 + Complex.I) / 5) * zB25 := by
      rw [hLMain_expand, h1, h3, h4, h2, hI3, hI2, hc2 h2]; ring
    have hre : (evalAll3 tIv).1.1.Mem (LMain25' χ s).re := by
      rw [hval]
      have heq : (-zA1 - Complex.I * zA2 + Complex.I * zA3 + zA4 - ((3 + Complex.I) / 5) * zB25).re =
          (((zA4.re - zA1.re) + zA2.im) - zA3.im) + (zB25.im - (3 : ℤ) * zB25.re) / ((5 : ℕ) : ℝ) := by
        simp [Complex.mul_re]; ring
      rw [heq]
      exact (((hA4.1.sub_mem hA1.1).add_mem hA2.2).sub_mem hA3.2).add_mem
        ((hT25.2.sub_mem (hT25.1.mulInt_mem 3)).divNat_mem (by norm_num : 0 < 5))
    have him : (evalAll3 tIv).1.2.Mem (LMain25' χ s).im := by
      rw [hval]
      have heq : (-zA1 - Complex.I * zA2 + Complex.I * zA3 + zA4 - ((3 + Complex.I) / 5) * zB25).im =
          (((zA4.im - zA1.im) - zA2.re) + zA3.re) + -(zB25.re + (3 : ℤ) * zB25.im) / ((5 : ℕ) : ℝ) := by
        simp [Complex.mul_im]; ring
      rw [heq]
      exact (((hA4.2.sub_mem hA1.2).sub_mem hA2.1).add_mem hA3.1).add_mem
        ((hT25.1.add_mem (hT25.2.mulInt_mem 3)).neg_mem.divNat_mem (by norm_num : 0 < 5))
    exact norm_le_of_checkNormLe hre him hok1
  · have hI3 : (-Complex.I : ℂ) ^ 3 = Complex.I := by linear_combination -Complex.I * Complex.I_sq
    have hI2 : (-Complex.I : ℂ) ^ 2 = -1 := by linear_combination Complex.I_sq
    have hval : LMain25' χ s = -zA1 + Complex.I * zA2 - Complex.I * zA3 + zA4 - ((3 - Complex.I) / 5) * zB25 := by
      rw [hLMain_expand, h1, h3, h4, h2, hI3, hI2, hc3 h2]; ring
    have hre : (evalAll3 tIv).2.2.1.Mem (LMain25' χ s).re := by
      rw [hval]
      have heq : (-zA1 + Complex.I * zA2 - Complex.I * zA3 + zA4 - ((3 - Complex.I) / 5) * zB25).re =
          (((zA4.re - zA1.re) - zA2.im) + zA3.im) + -((3 : ℤ) * zB25.re + zB25.im) / ((5 : ℕ) : ℝ) := by
        simp [Complex.mul_re]; ring
      rw [heq]
      exact (((hA4.1.sub_mem hA1.1).sub_mem hA2.2).add_mem hA3.2).add_mem
        (((hT25.1.mulInt_mem 3).add_mem hT25.2).neg_mem.divNat_mem (by norm_num : 0 < 5))
    have him : (evalAll3 tIv).2.2.2.Mem (LMain25' χ s).im := by
      rw [hval]
      have heq : (-zA1 + Complex.I * zA2 - Complex.I * zA3 + zA4 - ((3 - Complex.I) / 5) * zB25).im =
          (((zA4.im - zA1.im) + zA2.re) - zA3.re) + (zB25.re - (3 : ℤ) * zB25.im) / ((5 : ℕ) : ℝ) := by
        simp [Complex.mul_im]; ring
      rw [heq]
      exact (((hA4.2.sub_mem hA1.2).add_mem hA2.1).sub_mem hA3.1).add_mem
        ((hT25.1.sub_mem (hT25.2.mulInt_mem 3)).divNat_mem (by norm_num : 0 < 5))
    exact norm_le_of_checkNormLe hre him hok3

theorem line_deriv_five_aux (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (5 : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ≤ 2 := by
  have ht_ub : t ≤ 55 / 16 := by
    have hpi := Real.pi_lt_d20
    have he := Real.exp_one_lt_d9
    have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
    have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hprod : Real.pi * Real.exp 1 ≤ 3.14159265358979323847 * 2.7182818286 :=
      mul_le_mul hpi.le he.le he0 (by norm_num)
    linarith
  set j : ℕ := min 95 ⌊(t - 1) * (512 / 13 : ℝ)⌋₊
  have hj96 : j < 96 := lt_of_le_of_lt (min_le_left 95 _) (by norm_num)
  set tj : ℝ := 1 + (2 * (j : ℝ) + 1) * 13 / 1024
  have hdist : |t - tj| ≤ 13 / 1024 := by
    have hnonneg : 0 ≤ (t - 1) * (512 / 13 : ℝ) := by linarith
    by_cases hcap : ⌊(t - 1) * (512 / 13 : ℝ)⌋₊ ≤ 95
    · have hj_eq : j = ⌊(t - 1) * (512 / 13 : ℝ)⌋₊ := min_eq_right hcap
      have hlo : (j : ℝ) ≤ (t - 1) * (512 / 13 : ℝ) := by
        rw [hj_eq]; exact Nat.floor_le hnonneg
      have hhi : (t - 1) * (512 / 13 : ℝ) < (j : ℝ) + 1 := by
        rw [hj_eq]; exact Nat.lt_floor_add_one _
      rw [abs_le]; dsimp only [tj]; constructor <;> linarith
    · push Not at hcap
      have hj_eq : j = 95 := min_eq_left (by omega)
      have hlo : (96 : ℝ) ≤ (t - 1) * (512 / 13 : ℝ) := by
        have : 96 ≤ ⌊(t - 1) * (512 / 13 : ℝ)⌋₊ := by omega
        exact le_trans (by exact_mod_cast this) (Nat.floor_le hnonneg)
      rw [abs_le]; dsimp only [tj]; rw [hj_eq]; push_cast; constructor <;> linarith
  have hderiv := deriv_LFunction_eq χ hχ (s := 1 / 2 + (t : ℂ) * Complex.I) (by simp)
  have hrem := LRem25'_norm_le χ hχ ht1 ht_ub
  have hlip := LMain25'_lipschitz χ hχ t tj
  have hgrid := evalAll3_norm_le χ hχ hj96
  rw [hderiv]
  calc ‖LMain25' χ (1 / 2 + (t : ℂ) * Complex.I) + LRem25' χ (1 / 2 + (t : ℂ) * Complex.I)‖
      ≤ ‖LMain25' χ (1 / 2 + (t : ℂ) * Complex.I)‖ + ‖LRem25' χ (1 / 2 + (t : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ ≤ (‖LMain25' χ (1 / 2 + (tj : ℂ) * Complex.I)‖ +
          ‖LMain25' χ (1 / 2 + (t : ℂ) * Complex.I) - LMain25' χ (1 / 2 + (tj : ℂ) * Complex.I)‖) +
        ‖LRem25' χ (1 / 2 + (t : ℂ) * Complex.I)‖ := by
        refine add_le_add ?_ le_rfl
        have htri := norm_add_le (LMain25' χ (1 / 2 + (tj : ℂ) * Complex.I))
          (LMain25' χ (1 / 2 + (t : ℂ) * Complex.I) - LMain25' χ (1 / 2 + (tj : ℂ) * Complex.I))
        simpa only [add_sub_cancel] using htri
    _ ≤ (5 / 4 + 34 * (13 / 1024)) + 31 / 100 := by
        have hlip' : ‖LMain25' χ (1 / 2 + (t : ℂ) * Complex.I) - LMain25' χ (1 / 2 + (tj : ℂ) * Complex.I)‖ ≤
            34 * (13 / 1024) := le_trans hlip (by linarith)
        linarith
    _ ≤ 2 := by norm_num

end LineDerivFiveEngine

open Complex Set in
variable {q : ℕ} [NeZero q] in
theorem solution (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 5)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 2 := by
  subst hq
  exact LineDerivFiveEngine.line_deriv_five_aux χ hχ ht1 (by simpa using ht)
