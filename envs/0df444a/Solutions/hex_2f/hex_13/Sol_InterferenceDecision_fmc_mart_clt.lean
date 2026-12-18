-- Prove2me | solution 1 for InterferenceDecision.fmc_mart_clt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:44:48.430304+00:00
-- url     : https://prove2.me/submissions/27d68abe-03b4-4e79-a53e-9c7f84d7f1d9

import Mathlib
import Definitions.hex_ce.hex_9e.Def_InterferenceDecision_FiniteChain
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic
import Theorems.hex_0b.hex_66.Thm_InterferenceDecision_conv_inLaw_of_charFun


open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace MCLTp

variable {S : Type*} [Fintype S]

/-- product over consecutive pairs -/
def pp {M : Type*} [CommMonoid M] (G : S → S → M) (n : ℕ) (s : Fin n → S) : M :=
  ∏ i : Fin n, if hi : (i : ℕ) + 1 < n then G (s i) (s ⟨i + 1, hi⟩) else 1

/-- path weight -/
def pw (T : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) (s : Fin n → S) : ℝ :=
  (if hN : 0 < n then μ (s ⟨0, hN⟩) else 1) * pp (fun y x => T y x) n s

theorem snoc_lt {n : ℕ} (s : Fin n → S) (x : S) (k : ℕ) (hk : k < n) (hk' : k < n + 1) :
    (Fin.snoc (α := fun _ => S) s x ⟨k, hk'⟩ : S) = s ⟨k, hk⟩ := by
  simp [Fin.snoc, hk]

theorem snoc_eq {n : ℕ} (s : Fin n → S) (x : S) (hk' : n < n + 1) :
    (Fin.snoc (α := fun _ => S) s x ⟨n, hk'⟩ : S) = x := by
  simp [Fin.snoc]

theorem pp_snoc {M : Type*} [CommMonoid M] (G : S → S → M) (m : ℕ) (s : Fin (m + 1) → S)
    (x : S) : pp G (m + 2) (Fin.snoc s x) = pp G (m + 1) s * G (s (Fin.last m)) x := by
  unfold pp
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (n := m)]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, dite_false, mul_one]
  rw [dif_pos (by omega)]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [dif_pos (by omega), dif_pos (by omega)]
    simp [Fin.snoc]
  · simp [Fin.snoc]

theorem pw_snoc (T : Matrix S S ℝ) (μ : S → ℝ) (m : ℕ) (s : Fin (m + 1) → S) (x : S) :
    pw T μ (m + 2) (Fin.snoc s x) = pw T μ (m + 1) s * T (s (Fin.last m)) x := by
  unfold pw
  rw [pp_snoc, dif_pos (by omega), dif_pos (by omega), snoc_lt s x 0 (by omega)]
  ring

theorem sum_snoc {M : Type*} [AddCommMonoid M] (n : ℕ) (F : (Fin (n + 1) → S) → M) :
    ∑ t, F t = ∑ s : Fin n → S, ∑ x, F (Fin.snoc s x) := by
  rw [← (Fin.snocEquiv (fun _ => S)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem pp_one {M : Type*} [CommMonoid M] (G : S → S → M) (s : Fin 1 → S) : pp G 1 s = 1 := by
  simp [pp]

theorem pp_mul {M : Type*} [CommMonoid M] (G G' : S → S → M) (n : ℕ) (s : Fin n → S) :
    pp (fun y x => G y x * G' y x) n s = pp G n s * pp G' n s := by
  unfold pp
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp

theorem pw_nonneg (T : Matrix S S ℝ) (hT : InterferenceDecision.IsStochastic T) (μ : S → ℝ)
    (hμ : InterferenceDecision.IsProbVec μ) (n : ℕ) (s : Fin n → S) : 0 ≤ pw T μ n s := by
  unfold pw pp
  apply mul_nonneg
  · split_ifs
    · exact hμ.1 _
    · exact zero_le_one
  · apply Finset.prod_nonneg
    intro i _
    split_ifs
    · exact hT.1 _ _
    · exact zero_le_one

theorem pw_sum (T : Matrix S S ℝ) (hT : InterferenceDecision.IsStochastic T) (μ : S → ℝ)
    (hμ : InterferenceDecision.IsProbVec μ) (n : ℕ) : ∑ s, pw T μ n s = 1 := by
  rcases n with _ | n
  · simp [pw, pp]
  induction n with
  | zero =>
    rw [← hμ.2]
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    apply Finset.sum_congr rfl
    intro x _
    simp [pw, pp]
  | succ m ih =>
    rw [sum_snoc]
    simp_rw [pw_snoc, ← Finset.mul_sum, hT.2, mul_one]
    exact ih

end MCLTp


open MeasureTheory ProbabilityTheory Filter Topology Finset Complex
open scoped NNReal

namespace MCLTp

variable {S : Type*} [Fintype S]

/-- `(Th)(y)` -/
def Th (T : Matrix S S ℝ) (h : S → ℝ) (y : S) : ℝ := ∑ x, T y x * h x

/-- conditional variance -/
def vv (T : Matrix S S ℝ) (h : S → ℝ) (y : S) : ℝ := ∑ x, T y x * h x ^ 2 - (Th T h y) ^ 2

/-- the compensated increment factor -/
noncomputable def Gu (T : Matrix S S ℝ) (h : S → ℝ) (u : ℝ) (y x : S) : ℂ :=
  Complex.exp (((u * (h x - Th T h y) : ℝ) : ℂ) * I) * Complex.exp ((u ^ 2 * vv T h y / 2 : ℝ) : ℂ)

/-- one-step conditional expectation of `Gu` -/
noncomputable def psi (T : Matrix S S ℝ) (h : S → ℝ) (u : ℝ) (y : S) : ℂ :=
  ∑ x, (T y x : ℂ) * Gu T h u y x

section
variable (T : Matrix S S ℝ) (hT : InterferenceDecision.IsStochastic T) (h : S → ℝ)
include hT

theorem mean_zero (y : S) : ∑ x, T y x * (h x - Th T h y) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hT.2 y, one_mul, Th]
  ring

theorem vv_eq (y : S) : vv T h y = ∑ x, T y x * (h x - Th T h y) ^ 2 := by
  have e : ∀ x, T y x * (h x - Th T h y) ^ 2 =
      T y x * h x ^ 2 - 2 * Th T h y * (T y x * h x) + Th T h y ^ 2 * T y x := by
    intro x; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hT.2 y, vv]
  simp only [Th]; ring

theorem vv_nonneg (y : S) : 0 ≤ vv T h y := by
  rw [vv_eq T hT]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hT.1 _ _) (sq_nonneg _)

theorem abs_Th_le (y : S) : |Th T h y| ≤ ∑ x, |h x| := by
  unfold Th
  calc |∑ x, T y x * h x| ≤ ∑ x, |T y x * h x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, T y x * ∑ x', |h x'| := by
        apply Finset.sum_le_sum; intro x _
        rw [abs_mul, abs_of_nonneg (hT.1 _ _)]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun x => |h x|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ x)) (hT.1 _ _)
    _ = ∑ x', |h x'| := by rw [← Finset.sum_mul, hT.2 y, one_mul]

theorem abs_d_le (y x : S) : |h x - Th T h y| ≤ 2 * ∑ x, |h x| := by
  have h1 : |h x| ≤ ∑ x, |h x| :=
    Finset.single_le_sum (f := fun x => |h x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  have h2 := abs_Th_le T hT h y
  calc |h x - Th T h y| ≤ |h x| + |Th T h y| := abs_sub _ _
    _ ≤ _ := by linarith

theorem vv_le (y : S) : vv T h y ≤ ∑ y, vv T h y :=
  Finset.single_le_sum (f := fun y => vv T h y) (fun y _ => vv_nonneg T hT h y) (Finset.mem_univ y)

/-- Taylor: the characteristic-function part. -/
theorem phi_bound (u : ℝ) (y : S) (hu : |u| * (2 * ∑ x, |h x|) ≤ 1) :
    ‖∑ x, (T y x : ℂ) * Complex.exp (((u * (h x - Th T h y) : ℝ) : ℂ) * I) -
        ((1 - u ^ 2 * vv T h y / 2 : ℝ) : ℂ)‖ ≤ 2 * (∑ x, |h x|) ^ 3 * |u| ^ 3 := by
  set H := ∑ x, |h x| with hH
  have hterm : ∀ x, (T y x : ℂ) * (1 + ((u * (h x - Th T h y) : ℝ) : ℂ) * I +
      (((u * (h x - Th T h y) : ℝ) : ℂ) * I) ^ 2 / 2) =
      ((T y x - u ^ 2 * (T y x * (h x - Th T h y) ^ 2) / 2 : ℝ) : ℂ) +
        ((u * (T y x * (h x - Th T h y)) : ℝ) : ℂ) * I := by
    intro x
    push_cast
    ring_nf
    rw [I_sq]; ring
  have hsum : ∑ x, (T y x : ℂ) * (1 + ((u * (h x - Th T h y) : ℝ) : ℂ) * I +
      (((u * (h x - Th T h y) : ℝ) : ℂ) * I) ^ 2 / 2) = ((1 - u ^ 2 * vv T h y / 2 : ℝ) : ℂ) := by
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum]
    rw [← Finset.mul_sum, mean_zero T hT h]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
    congr 1
    rw [Finset.sum_sub_distrib, hT.2 y, ← Finset.sum_div, ← Finset.mul_sum, ← vv_eq T hT]
  rw [← hsum, ← Finset.sum_sub_distrib]
  calc ‖∑ x, ((T y x : ℂ) * Complex.exp (((u * (h x - Th T h y) : ℝ) : ℂ) * I) -
        (T y x : ℂ) * (1 + ((u * (h x - Th T h y) : ℝ) : ℂ) * I +
          (((u * (h x - Th T h y) : ℝ) : ℂ) * I) ^ 2 / 2))‖
      ≤ ∑ x, ‖(T y x : ℂ) * Complex.exp (((u * (h x - Th T h y) : ℝ) : ℂ) * I) -
        (T y x : ℂ) * (1 + ((u * (h x - Th T h y) : ℝ) : ℂ) * I +
          (((u * (h x - Th T h y) : ℝ) : ℂ) * I) ^ 2 / 2)‖ := norm_sum_le _ _
    _ ≤ ∑ x, T y x * (2 * H ^ 3 * |u| ^ 3) := by
        apply Finset.sum_le_sum; intro x _
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hT.1 _ _)]
        apply mul_le_mul_of_nonneg_left _ (hT.1 _ _)
        set z : ℂ := ((u * (h x - Th T h y) : ℝ) : ℂ) * I with hz
        have hzn : ‖z‖ = |u| * |h x - Th T h y| := by
          rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have hd := abs_d_le T hT h y x
        have hzle : ‖z‖ ≤ |u| * (2 * H) := by
          rw [hzn]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
        have hb := Complex.exp_bound (x := z) (le_trans hzle hu) (n := 3) (by norm_num)
        have e3 : ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ) = 1 + z + z ^ 2 / 2 := by
          simp [Finset.sum_range_succ, Nat.factorial]
        rw [e3] at hb
        refine le_trans hb ?_
        have hz3 : ‖z‖ ^ 3 ≤ (|u| * (2 * H)) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hzle 3
        norm_num [Nat.factorial]
        have hH0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
        nlinarith [abs_nonneg u, pow_nonneg (abs_nonneg u) 3, pow_nonneg hH0 3]
    _ = 2 * H ^ 3 * |u| ^ 3 := by rw [← Finset.sum_mul, hT.2 y, one_mul]

/-- The one-step factor is `1 + O(|u|³)`. -/
theorem psi_bound (u : ℝ) (y : S)
    (hu : |u| ≤ 1 / (2 * ∑ x, |h x| + ∑ y, vv T h y + 1)) :
    ‖psi T h u y - 1‖ ≤ (6 * (∑ x, |h x|) ^ 3 + (∑ y, vv T h y) ^ 2 / 2) * |u| ^ 3 := by
  set H := ∑ x, |h x| with hH
  set Vb := ∑ y, vv T h y with hVb
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hVb0 : 0 ≤ Vb := Finset.sum_nonneg fun y _ => vv_nonneg T hT h y
  have hden : 0 < 2 * H + Vb + 1 := by linarith
  have hu1 : |u| * (2 * H + Vb + 1) ≤ 1 := by
    rw [le_div_iff₀ hden] at hu; linarith
  have hua : |u| ≤ 1 := by nlinarith [abs_nonneg u]
  have huH : |u| * (2 * H) ≤ 1 := by nlinarith [abs_nonneg u]
  have huV : |u| * Vb ≤ 1 := by nlinarith [abs_nonneg u]
  set v := vv T h y with hv
  have hv0 : 0 ≤ v := vv_nonneg T hT h y
  have hvV : v ≤ Vb := vv_le T hT h y
  set a : ℝ := u ^ 2 * v / 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have hu2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have ha1 : a ≤ 1 := by
    have h1 : |u| ^ 2 ≤ |u| := by nlinarith [abs_nonneg u]
    have : u ^ 2 * v ≤ |u| * Vb := by
      rw [hu2]
      calc |u| ^ 2 * v ≤ |u| * v := mul_le_mul_of_nonneg_right h1 hv0
        _ ≤ |u| * Vb := mul_le_mul_of_nonneg_left hvV (abs_nonneg u)
    linarith
  have hpsi : psi T h u y = Complex.exp (a : ℂ) *
      ∑ x, (T y x : ℂ) * Complex.exp (((u * (h x - Th T h y) : ℝ) : ℂ) * I) := by
    unfold psi Gu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring
  set φ := ∑ x, (T y x : ℂ) * Complex.exp (((u * (h x - Th T h y) : ℝ) : ℂ) * I) with hφ
  have hφb := phi_bound T hT h u y huH
  rw [← hφ] at hφb
  have hsplit : psi T h u y - 1 = Complex.exp (a : ℂ) * (φ - ((1 - a : ℝ) : ℂ)) +
      ((Real.exp a * (1 - a) - 1 : ℝ) : ℂ) := by
    rw [hpsi]; push_cast; rw [← Complex.ofReal_exp]; ring
  rw [hsplit]
  have hea : Real.exp a ≤ 3 := by
    have := Real.exp_one_lt_d9
    have h2 : Real.exp a ≤ Real.exp 1 := Real.exp_le_exp.2 ha1
    linarith
  have hr : |Real.exp a - 1 - a| ≤ a ^ 2 := Real.abs_exp_sub_one_sub_id_le (by
    rw [abs_of_nonneg ha0]; exact ha1)
  have h2 : |Real.exp a * (1 - a) - 1| ≤ 2 * a ^ 2 := by
    have e : Real.exp a * (1 - a) - 1 = -a ^ 2 + (Real.exp a - 1 - a) * (1 - a) := by ring
    rw [e]
    calc |-a ^ 2 + (Real.exp a - 1 - a) * (1 - a)|
        ≤ |-a ^ 2| + |(Real.exp a - 1 - a) * (1 - a)| := abs_add_le _ _
      _ ≤ a ^ 2 + a ^ 2 * 1 := by
          rw [abs_neg, abs_of_nonneg (sq_nonneg a), abs_mul]
          gcongr
          rw [abs_of_nonneg (by linarith)]; linarith
      _ = 2 * a ^ 2 := by ring
  have ha2 : 2 * a ^ 2 ≤ Vb ^ 2 / 2 * |u| ^ 3 := by
    have : a ≤ |u| ^ 2 * Vb / 2 := by
      rw [ha, hu2]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvV (by positivity)) (by norm_num)
    have h4 : |u| ^ 4 ≤ |u| ^ 3 := by
      calc |u| ^ 4 = |u| ^ 3 * |u| := by ring
        _ ≤ |u| ^ 3 * 1 := mul_le_mul_of_nonneg_left hua (by positivity)
        _ = |u| ^ 3 := by ring
    calc 2 * a ^ 2 ≤ 2 * (|u| ^ 2 * Vb / 2) ^ 2 := by gcongr
      _ = Vb ^ 2 / 2 * |u| ^ 4 := by ring
      _ ≤ Vb ^ 2 / 2 * |u| ^ 3 := by gcongr
  calc ‖Complex.exp (a : ℂ) * (φ - ((1 - a : ℝ) : ℂ)) + ((Real.exp a * (1 - a) - 1 : ℝ) : ℂ)‖
      ≤ ‖Complex.exp (a : ℂ) * (φ - ((1 - a : ℝ) : ℂ))‖ + ‖((Real.exp a * (1 - a) - 1 : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ 3 * (2 * H ^ 3 * |u| ^ 3) + Vb ^ 2 / 2 * |u| ^ 3 := by
        rw [norm_mul, Complex.norm_exp_ofReal, Complex.norm_real, Real.norm_eq_abs]
        have hu' : u ^ 2 * vv T h y / 2 = a := rfl
        have hφb' : ‖φ - ((1 - a : ℝ) : ℂ)‖ ≤ 2 * H ^ 3 * |u| ^ 3 := by
          simpa [ha, hv] using hφb
        gcongr
        · linarith
    _ = (6 * H ^ 3 + Vb ^ 2 / 2) * |u| ^ 3 := by ring

end

end MCLTp


open MeasureTheory ProbabilityTheory Filter Topology Finset Complex
open scoped NNReal

namespace MCLTp

variable {S : Type*} [Fintype S]

/-- the martingale sum `∑_{i+1<n} (h(s_{i+1}) − Th(s_i))` -/
noncomputable def Bsum (T : Matrix S S ℝ) (h : S → ℝ) (n : ℕ) (s : Fin n → S) : ℝ :=
  ∑ i : Fin n, if hi : (i : ℕ) + 1 < n then h (s ⟨i + 1, hi⟩) - Th T h (s i) else 0

/-- the compensator sum `∑_{i+1<n} v(s_i)` -/
noncomputable def Vv (T : Matrix S S ℝ) (h : S → ℝ) (n : ℕ) (s : Fin n → S) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) + 1 < n then vv T h (s i) else 0

theorem pp_Gu_eq (T : Matrix S S ℝ) (h : S → ℝ) (u : ℝ) (n : ℕ) (s : Fin n → S) :
    pp (Gu T h u) n s =
      Complex.exp ((((u * Bsum T h n s) : ℝ) : ℂ) * I + ((u ^ 2 * Vv T h n s / 2 : ℝ) : ℂ)) := by
  unfold pp Gu Bsum Vv
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Complex.ofReal_sum, Complex.ofReal_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs with hi
  · rw [← Complex.exp_add]
  · simp

theorem step_sum (T : Matrix S S ℝ) (μ : S → ℝ) (h : S → ℝ) (u : ℝ) (m : ℕ) :
    ∑ t : Fin (m + 2) → S, (pw T μ (m + 2) t : ℂ) * pp (Gu T h u) (m + 2) t =
      ∑ s : Fin (m + 1) → S, (pw T μ (m + 1) s : ℂ) * pp (Gu T h u) (m + 1) s *
        psi T h u (s (Fin.last m)) := by
  rw [sum_snoc]
  apply Finset.sum_congr rfl
  intro s _
  simp only [pw_snoc, pp_snoc, psi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  push_cast; ring

section
variable (T : Matrix S S ℝ) (hT : InterferenceDecision.IsStochastic T) (h : S → ℝ)
include hT

theorem norm_Gu_le (u : ℝ) (y x : S) :
    ‖Gu T h u y x‖ ≤ Real.exp (u ^ 2 * (∑ y, vv T h y) / 2) := by
  unfold Gu
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal, one_mul]
  apply Real.exp_le_exp.2
  have := vv_le T hT h y
  have : u ^ 2 * vv T h y ≤ u ^ 2 * ∑ y, vv T h y := mul_le_mul_of_nonneg_left this (sq_nonneg u)
  linarith

theorem norm_pp_le (u : ℝ) (n : ℕ) (s : Fin n → S) :
    ‖pp (Gu T h u) n s‖ ≤ Real.exp (u ^ 2 * (∑ y, vv T h y) / 2) ^ n := by
  unfold pp
  rw [norm_prod]
  calc ∏ i : Fin n, ‖(if hi : (i : ℕ) + 1 < n then Gu T h u (s i) (s ⟨i + 1, hi⟩) else 1)‖
      ≤ ∏ _i : Fin n, Real.exp (u ^ 2 * (∑ y, vv T h y) / 2) := by
        apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        intro i _
        split_ifs
        · exact norm_Gu_le T hT h u _ _
        · rw [norm_one]; exact Real.one_le_exp (by
            have := Finset.sum_nonneg fun y (_ : y ∈ univ) => vv_nonneg T hT h y
            positivity)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem induct_bound (μ : S → ℝ) (hμ : InterferenceDecision.IsProbVec μ) (u : ℝ)
    (hu : |u| ≤ 1 / (2 * ∑ x, |h x| + ∑ y, vv T h y + 1)) (m : ℕ) :
    ‖∑ t : Fin (m + 1) → S, (pw T μ (m + 1) t : ℂ) * pp (Gu T h u) (m + 1) t - 1‖ ≤
      m * Real.exp (u ^ 2 * (∑ y, vv T h y) / 2) ^ (m + 1) *
        ((6 * (∑ x, |h x|) ^ 3 + (∑ y, vv T h y) ^ 2 / 2) * |u| ^ 3) := by
  set c := Real.exp (u ^ 2 * (∑ y, vv T h y) / 2) with hc
  set ε := (6 * (∑ x, |h x|) ^ 3 + (∑ y, vv T h y) ^ 2 / 2) * |u| ^ 3 with hε
  have hc1 : 1 ≤ c := Real.one_le_exp (by
    have := Finset.sum_nonneg fun y (_ : y ∈ univ) => vv_nonneg T hT h y
    positivity)
  have hε0 : 0 ≤ ε := by
    have := Finset.sum_nonneg fun x (_ : x ∈ univ) => abs_nonneg (h x)
    positivity
  induction m with
  | zero =>
    have : ∑ t : Fin 1 → S, (pw T μ 1 t : ℂ) * pp (Gu T h u) 1 t = 1 := by
      simp only [pp_one, mul_one]
      rw [← Complex.ofReal_sum, pw_sum T hT μ hμ 1, Complex.ofReal_one]
    rw [this]; simp
  | succ m ih =>
    rw [step_sum]
    have e : ∑ s : Fin (m + 1) → S, (pw T μ (m + 1) s : ℂ) * pp (Gu T h u) (m + 1) s *
        psi T h u (s (Fin.last m)) - 1 =
        ∑ s : Fin (m + 1) → S, (pw T μ (m + 1) s : ℂ) * pp (Gu T h u) (m + 1) s *
          (psi T h u (s (Fin.last m)) - 1) +
        (∑ s : Fin (m + 1) → S, (pw T μ (m + 1) s : ℂ) * pp (Gu T h u) (m + 1) s - 1) := by
      rw [← sub_eq_zero]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_one]
      ring
    rw [e]
    have h1 : ‖∑ s : Fin (m + 1) → S, (pw T μ (m + 1) s : ℂ) * pp (Gu T h u) (m + 1) s *
          (psi T h u (s (Fin.last m)) - 1)‖ ≤ c ^ (m + 1) * ε := by
      calc _ ≤ ∑ s : Fin (m + 1) → S, ‖(pw T μ (m + 1) s : ℂ) * pp (Gu T h u) (m + 1) s *
            (psi T h u (s (Fin.last m)) - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ s : Fin (m + 1) → S, pw T μ (m + 1) s * (c ^ (m + 1) * ε) := by
          apply Finset.sum_le_sum; intro s _
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (pw_nonneg T hT μ hμ _ s), mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (pw_nonneg T hT μ hμ _ s)
          exact mul_le_mul (norm_pp_le T hT h u _ s) (psi_bound T hT h u _ hu)
            (norm_nonneg _) (by positivity)
        _ = c ^ (m + 1) * ε := by rw [← Finset.sum_mul, pw_sum T hT μ hμ, one_mul]
    calc _ ≤ c ^ (m + 1) * ε + m * c ^ (m + 1) * ε := (norm_add_le _ _).trans (add_le_add h1 ih)
      _ = (m + 1) * c ^ (m + 1) * ε := by ring
      _ ≤ (m + 1) * c ^ (m + 1 + 1) * ε := by
          apply mul_le_mul_of_nonneg_right _ hε0
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_right₀ hc1 (Nat.le_succ _)
      _ = ((m + 1 : ℕ) : ℝ) * c ^ (m + 1 + 1) * ε := by push_cast; ring

omit hT in
/-- boundary identity -/
theorem boundary (m : ℕ) (s : Fin (m + 1) → S) :
    ∑ i, (h (s i) - Th T h (s i)) - Bsum T h (m + 1) s = h (s 0) - Th T h (s (Fin.last m)) := by
  unfold Bsum
  rw [Fin.sum_univ_castSucc (f := fun i => if hi : (i : ℕ) + 1 < m + 1 then
    h (s ⟨i + 1, hi⟩) - Th T h (s i) else 0)]
  simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, dite_false, add_zero]
  have e1 : ∀ i : Fin m, (if hi : (i : ℕ) + 1 < m + 1 then
      h (s ⟨i + 1, hi⟩) - Th T h (s (Fin.castSucc i)) else 0) =
      h (s i.succ) - Th T h (s (Fin.castSucc i)) := by
    intro i; rw [dif_pos (by omega)]; rfl
  simp only [e1, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (f := fun i => Th T h (s i)), Fin.sum_univ_succ (f := fun i => h (s i))]
  ring

omit hT in
theorem vv_boundary (m : ℕ) (s : Fin (m + 1) → S) :
    ∑ i, vv T h (s i) - Vv T h (m + 1) s = vv T h (s (Fin.last m)) := by
  unfold Vv
  rw [Fin.sum_univ_castSucc (f := fun i => if (i : ℕ) + 1 < m + 1 then vv T h (s i) else 0),
    Fin.sum_univ_castSucc (f := fun i => vv T h (s i))]
  simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, if_false, add_zero]
  have e1 : ∀ i : Fin m, (if (i : ℕ) + 1 < m + 1 then vv T h (s (Fin.castSucc i)) else 0) =
      vv T h (s (Fin.castSucc i)) := fun i => if_pos (by omega)
  simp only [e1]; ring

end

theorem abs_exp_neg_sub_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  rcases le_total a b with hab | hab
  · have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; ring_nf
    have h2 := Real.add_one_le_exp (-(b - a))
    have h3 : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 := Real.exp_pos (-a)
    rw [abs_of_nonneg (by rw [h1]; nlinarith), abs_of_nonpos (by linarith), h1]
    nlinarith
  · have h1 : Real.exp (-a) = Real.exp (-b) * Real.exp (-(a - b)) := by
      rw [← Real.exp_add]; ring_nf
    have h2 := Real.add_one_le_exp (-(a - b))
    have h3 : Real.exp (-(a - b)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 := Real.exp_pos (-b)
    rw [abs_of_nonpos (by rw [h1]; nlinarith), abs_of_nonneg (by linarith), h1]
    nlinarith

theorem abs_exp_neg_sub_le_one (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ 1 := by
  have h1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have := Real.exp_pos (-a); have := Real.exp_pos (-b)
  rw [abs_le]; constructor <;> linarith

theorem norm_cexp_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have e : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      Complex.exp ((b : ℂ) * I) * (Complex.exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  simpa [Real.norm_eq_abs] using this

/-- a squeeze for limits -/
theorem tendsto_of_eps (x : ℕ → ℂ) (g : ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ ε > 0, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ᶠ N in atTop, ‖x N - g‖ ≤ b N + c * ε) :
    Tendsto x atTop (𝓝 g) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨b, hb0, hev⟩ := hb (η / (2 * (c + 1))) (by positivity)
  have hb' := (Metric.tendsto_atTop.1 hb0) (η / 2) (by positivity)
  obtain ⟨N1, hN1⟩ := hb'
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hev
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have h1 := hN1 N (le_of_max_le_left hN)
  have h2 := hN2 N (le_of_max_le_right hN)
  rw [Real.dist_eq, sub_zero] at h1
  rw [dist_eq_norm]
  have h3 : c * (η / (2 * (c + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have := abs_lt.1 h1
  linarith

end MCLTp


open MeasureTheory ProbabilityTheory Filter Topology Finset Complex
open scoped NNReal

namespace MCLTp

variable {S : Type*} [Fintype S]

section
variable (T : Matrix S S ℝ) (hT : InterferenceDecision.IsStochastic T) (h : S → ℝ)
  (μ : S → ℝ) (hμ : InterferenceDecision.IsProbVec μ)
include hT hμ

theorem Vv_nonneg (n : ℕ) (s : Fin n → S) : 0 ≤ Vv T h n s := by
  unfold Vv
  apply Finset.sum_nonneg; intro i _
  split_ifs
  · exact vv_nonneg T hT h _
  · exact le_rfl

/-- The core estimate for `N = m + 1`. -/
theorem core_bound (σ2 : ℝ) (hσ : 0 ≤ σ2) (t ε : ℝ) (hε : 0 < ε) (m : ℕ)
    (hu : |t| / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 1 / (2 * ∑ x, |h x| + ∑ y, vv T h y + 1)) :
    ‖∑ s : Fin (m + 1) → S, (pw T μ (m + 1) s : ℂ) *
        Complex.exp (((t * ((∑ i, (h (s i) - Th T h (s i))) / Real.sqrt ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * I) -
      ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)‖ ≤
      (|t| * (2 * ∑ x, |h x|) + Real.exp (t ^ 2 * (∑ y, vv T h y) / 2) *
          (6 * (∑ x, |h x|) ^ 3 + (∑ y, vv T h y) ^ 2 / 2) * |t| ^ 3) *
          (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) +
        Real.exp (t ^ 2 * (∑ y, vv T h y) / 2) * (t ^ 2 / 2) *
          ((∑ y, vv T h y) * (1 / ((m + 1 : ℕ) : ℝ))) +
        Real.exp (t ^ 2 * (∑ y, vv T h y) / 2) *
          InterferenceDecision.probOf (pw T μ (m + 1))
            (fun s => ε < |(∑ i, vv T h (s i)) / ((m + 1 : ℕ) : ℝ) - σ2|) +
        Real.exp (t ^ 2 * (∑ y, vv T h y) / 2) * (t ^ 2 / 2) * ε := by
  set H := ∑ x, |h x| with hH
  set Vb := ∑ y, vv T h y with hVb
  set C := 6 * H ^ 3 + Vb ^ 2 / 2 with hC
  set K := Real.exp (t ^ 2 * Vb / 2) with hK
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; positivity
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  set u := t / Real.sqrt N with hudef
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hVb0 : 0 ≤ Vb := Finset.sum_nonneg fun y _ => vv_nonneg T hT h y
  have hC0 : 0 ≤ C := by positivity
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  have habsu : |u| = |t| / Real.sqrt N := by rw [hudef, abs_div, abs_of_pos hsN]
  have hu2 : u ^ 2 = t ^ 2 / N := by rw [hudef, div_pow, Real.sq_sqrt hN.le]
  have hu' : |u| ≤ 1 / (2 * H + Vb + 1) := by rw [habsu]; exact hu
  set y0 := t ^ 2 * σ2 / 2 with hy0
  have hy00 : 0 ≤ y0 := by positivity
  -- the four sums
  set A := ∑ s : Fin (m + 1) → S, (pw T μ (m + 1) s : ℂ) *
        Complex.exp (((t * ((∑ i, (h (s i) - Th T h (s i))) / Real.sqrt N) : ℝ) : ℂ) * I) with hA
  set Bc := ∑ s : Fin (m + 1) → S, (pw T μ (m + 1) s : ℂ) *
        Complex.exp ((((u * Bsum T h (m + 1) s) : ℝ) : ℂ) * I) with hBc
  set P := ∑ s : Fin (m + 1) → S, (pw T μ (m + 1) s : ℂ) * pp (Gu T h u) (m + 1) s with hP
  have hw0 := pw_nonneg T hT μ hμ (m + 1)
  have hw1 := pw_sum T hT μ hμ (m + 1)
  -- claim 1
  have c1 : ‖A - Bc‖ ≤ |t| * (2 * H) * (1 / Real.sqrt N) := by
    rw [hA, hBc, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ s : Fin (m + 1) → S, ‖(pw T μ (m + 1) s : ℂ) *
            Complex.exp (((t * ((∑ i, (h (s i) - Th T h (s i))) / Real.sqrt N) : ℝ) : ℂ) * I) -
          (pw T μ (m + 1) s : ℂ) * Complex.exp ((((u * Bsum T h (m + 1) s) : ℝ) : ℂ) * I)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ s : Fin (m + 1) → S, pw T μ (m + 1) s * (|t| * (2 * H) * (1 / Real.sqrt N)) := by
          apply Finset.sum_le_sum; intro s _
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 s)]
          apply mul_le_mul_of_nonneg_left _ (hw0 s)
          have hb : |t * ((∑ i, (h (s i) - Th T h (s i))) / Real.sqrt N) - u * Bsum T h (m + 1) s| =
              |u| * |h (s 0) - Th T h (s (Fin.last m))| := by
            rw [← abs_mul]; congr 1
            rw [← boundary T h m s, hudef]; ring
          refine (norm_cexp_sub_le _ _).trans ?_
          rw [hb, habsu]
          have := abs_d_le T hT h (s (Fin.last m)) (s 0)
          calc |t| / Real.sqrt N * |h (s 0) - Th T h (s (Fin.last m))|
              ≤ |t| / Real.sqrt N * (2 * H) :=
                mul_le_mul_of_nonneg_left this (div_nonneg (abs_nonneg _) hsN.le)
            _ = _ := by ring
      _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
  -- claim 2
  have c2 : Bc = ∑ s : Fin (m + 1) → S, (pw T μ (m + 1) s : ℂ) * pp (Gu T h u) (m + 1) s *
      ((Real.exp (-(u ^ 2 * Vv T h (m + 1) s / 2)) : ℝ) : ℂ) := by
    rw [hBc]; apply Finset.sum_congr rfl; intro s _
    rw [pp_Gu_eq, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  -- claim 3
  have c3 : Bc - ((Real.exp (-y0) : ℝ) : ℂ) =
      ∑ s : Fin (m + 1) → S, (pw T μ (m + 1) s : ℂ) * pp (Gu T h u) (m + 1) s *
        (((Real.exp (-(u ^ 2 * Vv T h (m + 1) s / 2)) - Real.exp (-y0) : ℝ) : ℂ)) +
      ((Real.exp (-y0) : ℝ) : ℂ) * (P - 1) := by
    rw [c2, hP, mul_sub, Finset.mul_sum, mul_one]
    rw [← sub_eq_zero]
    simp only [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
    ring_nf
  -- claim 4
  have c4 : ‖∑ s : Fin (m + 1) → S, (pw T μ (m + 1) s : ℂ) * pp (Gu T h u) (m + 1) s *
        (((Real.exp (-(u ^ 2 * Vv T h (m + 1) s / 2)) - Real.exp (-y0) : ℝ) : ℂ))‖ ≤
      K * InterferenceDecision.probOf (pw T μ (m + 1))
            (fun s => ε < |(∑ i, vv T h (s i)) / N - σ2|) + K * ((t ^ 2 / 2) * (Vb * (1 / N) + ε)) := by
    refine (norm_sum_le _ _).trans ?_
    unfold InterferenceDecision.probOf
    rw [Finset.mul_sum]
    have : K * ((t ^ 2 / 2) * (Vb * (1 / N) + ε)) =
        ∑ s : Fin (m + 1) → S, K * ((t ^ 2 / 2) * (Vb * (1 / N) + ε)) * pw T μ (m + 1) s := by
      rw [← Finset.mul_sum, hw1, mul_one]
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro s _
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (hw0 s)]
    have hpp := norm_pp_le T hT h u (m + 1) s
    have hKe : Real.exp (u ^ 2 * Vb / 2) ^ (m + 1) = K := by
      rw [← Real.exp_nat_mul, hK]; congr 1
      rw [hu2, hNdef]; push_cast; field_simp
    rw [hKe] at hpp
    have hx0 : 0 ≤ u ^ 2 * Vv T h (m + 1) s / 2 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (Vv_nonneg T hT h μ hμ _ s)) (by norm_num)
    have hd1 := abs_exp_neg_sub_le_one _ _ hx0 hy00
    have hd2 := abs_exp_neg_sub_le _ _ hx0 hy00
    have hvb := vv_boundary T h m s
    have hvl := vv_nonneg T hT h (s (Fin.last m))
    have hvlb := vv_le T hT h (s (Fin.last m))
    have hdiff : |u ^ 2 * Vv T h (m + 1) s / 2 - y0| ≤ (t ^ 2 / 2) *
        (Vb * (1 / N) + |(∑ i, vv T h (s i)) / N - σ2|) := by
      have e : u ^ 2 * Vv T h (m + 1) s / 2 - y0 = (t ^ 2 / 2) *
          ((Vv T h (m + 1) s - ∑ i, vv T h (s i)) / N + ((∑ i, vv T h (s i)) / N - σ2)) := by
        rw [hu2, hy0]; field_simp; ring
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_div, abs_of_pos hN, abs_sub_comm, hvb, abs_of_nonneg hvl]
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hvlb (by positivity)
    have hpw := hw0 s
    split_ifs with hE
    · calc pw T μ (m + 1) s * ‖pp (Gu T h u) (m + 1) s‖ *
            |Real.exp (-(u ^ 2 * Vv T h (m + 1) s / 2)) - Real.exp (-y0)|
          ≤ pw T μ (m + 1) s * K * 1 := by gcongr
        _ ≤ K * pw T μ (m + 1) s + K * ((t ^ 2 / 2) * (Vb * (1 / N) + ε)) * pw T μ (m + 1) s := by
          have : 0 ≤ K * ((t ^ 2 / 2) * (Vb * (1 / N) + ε)) * pw T μ (m + 1) s := by positivity
          linarith
    · push Not at hE
      calc pw T μ (m + 1) s * ‖pp (Gu T h u) (m + 1) s‖ *
            |Real.exp (-(u ^ 2 * Vv T h (m + 1) s / 2)) - Real.exp (-y0)|
          ≤ pw T μ (m + 1) s * K * ((t ^ 2 / 2) * (Vb * (1 / N) + ε)) := by
            gcongr
            refine hd2.trans (hdiff.trans ?_)
            gcongr
        _ = K * 0 + K * ((t ^ 2 / 2) * (Vb * (1 / N) + ε)) * pw T μ (m + 1) s := by ring
  -- claim 5
  have c5 : ‖P - 1‖ ≤ K * C * |t| ^ 3 * (1 / Real.sqrt N) := by
    have hb := induct_bound T hT h μ hμ u hu' m
    have hKe : Real.exp (u ^ 2 * Vb / 2) ^ (m + 1) = K := by
      rw [← Real.exp_nat_mul, hK]; congr 1
      rw [hu2, hNdef]; push_cast; field_simp
    rw [hKe] at hb
    refine hb.trans ?_
    rw [habsu]
    have hm : (m : ℝ) ≤ N := by rw [hNdef]; push_cast; linarith
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
    have e : (|t| / Real.sqrt N) ^ 3 = |t| ^ 3 * (1 / Real.sqrt N) / N := by
      field_simp
      rw [hsq]
    rw [e]
    have hpos : 0 ≤ K * C * |t| ^ 3 * (1 / Real.sqrt N) := by positivity
    calc (m : ℝ) * K * (C * (|t| ^ 3 * (1 / Real.sqrt N) / N))
        = (m / N) * (K * C * |t| ^ 3 * (1 / Real.sqrt N)) := by field_simp
      _ ≤ 1 * (K * C * |t| ^ 3 * (1 / Real.sqrt N)) := by
          apply mul_le_mul_of_nonneg_right _ hpos
          rw [div_le_one hN]; exact hm
      _ = _ := one_mul _
  -- assemble
  have hy0' : t ^ 2 * σ2 / 2 = y0 := rfl
  have hfin : A - ((Real.exp (-y0) : ℝ) : ℂ) = (A - Bc) + (Bc - ((Real.exp (-y0) : ℝ) : ℂ)) := by ring
  have hg1 : ‖((Real.exp (-y0) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith)
  show ‖A - ((Real.exp (-y0) : ℝ) : ℂ)‖ ≤ _
  rw [hfin, c3]
  have h5 : ‖((Real.exp (-y0) : ℝ) : ℂ) * (P - 1)‖ ≤ K * C * |t| ^ 3 * (1 / Real.sqrt N) := by
    rw [norm_mul]
    calc _ ≤ 1 * ‖P - 1‖ := mul_le_mul_of_nonneg_right hg1 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact c5
  calc _ ≤ ‖A - Bc‖ + (‖∑ s : Fin (m + 1) → S, (pw T μ (m + 1) s : ℂ) * pp (Gu T h u) (m + 1) s *
        (((Real.exp (-(u ^ 2 * Vv T h (m + 1) s / 2)) - Real.exp (-y0) : ℝ) : ℂ))‖ +
        ‖((Real.exp (-y0) : ℝ) : ℂ) * (P - 1)‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ |t| * (2 * H) * (1 / Real.sqrt N) + ((K * InterferenceDecision.probOf (pw T μ (m + 1))
            (fun s => ε < |(∑ i, vv T h (s i)) / N - σ2|) + K * ((t ^ 2 / 2) * (Vb * (1 / N) + ε))) +
        K * C * |t| ^ 3 * (1 / Real.sqrt N)) := by gcongr
    _ = _ := by ring

theorem main (σ2 : ℝ) (hσ : 0 ≤ σ2)
    (hv : InterferenceDecision.ConvInProb (Ω := fun N => Fin N → S) (fun N s => pw T μ N s)
      (fun N s => (∑ i, vv T h (s i)) / N) σ2) :
    InterferenceDecision.ConvInLaw (Ω := fun N => Fin N → S) (fun N s => pw T μ N s)
      (fun N s => (∑ i, (h (s i) - Th T h (s i))) / Real.sqrt N) (gaussianReal 0 σ2.toNNReal) := by
  apply InterferenceDecision.conv_inLaw_of_charFun (fun N s => pw T μ N s) _
    (fun N s => pw_nonneg T hT μ hμ N s) (fun N => pw_sum T hT μ hμ N)
  intro t
  have hg : charFun (gaussianReal 0 σ2.toNNReal) t = ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ) := by
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    rw [Real.coe_toNNReal _ hσ]; push_cast; ring
  rw [hg]
  set H := ∑ x, |h x| with hH
  set Vb := ∑ y, vv T h y with hVb
  set K := Real.exp (t ^ 2 * Vb / 2) with hK
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hVb0 : 0 ≤ Vb := Finset.sum_nonneg fun y _ => vv_nonneg T hT h y
  apply tendsto_of_eps _ _ (K * (t ^ 2 / 2)) (by positivity)
  intro ε hε
  refine ⟨fun N => (|t| * (2 * H) + K * (6 * H ^ 3 + Vb ^ 2 / 2) * |t| ^ 3) * (1 / Real.sqrt N) +
      K * (t ^ 2 / 2) * (Vb * (1 / (N : ℝ))) +
      K * InterferenceDecision.probOf (pw T μ N) (fun s => ε < |(∑ i, vv T h (s i)) / N - σ2|),
    ?_, ?_⟩
  · have h1 : Tendsto (fun N : ℕ => 1 / Real.sqrt N) atTop (𝓝 0) := by
      have : Tendsto (fun N : ℕ => Real.sqrt (1 / (N : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Real.sqrt_zero] at this
      refine this.congr fun N => ?_
      rw [Real.sqrt_div' 1 (Nat.cast_nonneg N), Real.sqrt_one]
    have h2 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h3 := hv ε hε
    have := ((h1.const_mul (|t| * (2 * H) + K * (6 * H ^ 3 + Vb ^ 2 / 2) * |t| ^ 3)).add
      ((h2.const_mul Vb).const_mul (K * (t ^ 2 / 2)))).add (h3.const_mul K)
    convert this using 2
    simp
  · have hδ : 0 < 1 / (2 * H + Vb + 1) := by positivity
    have h1 : Tendsto (fun N : ℕ => |t| / Real.sqrt N) atTop (𝓝 0) := by
      have : Tendsto (fun N : ℕ => Real.sqrt (1 / (N : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Real.sqrt_zero] at this
      have := this.const_mul |t|
      rw [mul_zero] at this
      refine this.congr fun N => ?_
      rw [Real.sqrt_div' 1 (Nat.cast_nonneg N), Real.sqrt_one]; ring
    filter_upwards [h1.eventually (ge_mem_nhds hδ), eventually_ge_atTop 1] with N hN hN1
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have := core_bound T hT h μ hμ σ2 hσ t ε hε m hN
    refine le_trans this (le_of_eq ?_)
    ring

end

end MCLTp

open InterferenceDecision in
theorem solution {S : Type*} [Fintype S] [DecidableEq S] (T : Matrix S S ℝ)
    (hT : IsStochastic T) (μ : S → ℝ) (hμ : IsProbVec μ) (h : S → ℝ) (σ2 : ℝ) (hσ : 0 ≤ σ2)
    (hv : ConvInProb (Ω := fun N => Fin N → S)
      (fun N s => (if hN : 0 < N then μ (s ⟨0, hN⟩) else 1) *
        ∏ i : Fin N, if hi : (i : ℕ) + 1 < N then T (s i) (s ⟨i + 1, hi⟩) else 1)
      (fun N s => (∑ i, (∑ x', T (s i) x' * h x' ^ 2 - (∑ x', T (s i) x' * h x') ^ 2)) / N) σ2) :
    ConvInLaw (Ω := fun N => Fin N → S)
      (fun N s => (if hN : 0 < N then μ (s ⟨0, hN⟩) else 1) *
        ∏ i : Fin N, if hi : (i : ℕ) + 1 < N then T (s i) (s ⟨i + 1, hi⟩) else 1)
      (fun N s => (∑ i, (h (s i) - ∑ x', T (s i) x' * h x')) / Real.sqrt N)
      (gaussianReal 0 σ2.toNNReal) :=
  MCLTp.main T hT h μ hμ σ2 hσ hv
