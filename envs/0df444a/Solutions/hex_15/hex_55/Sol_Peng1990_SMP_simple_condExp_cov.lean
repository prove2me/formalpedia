-- Prove2me | solution 1 for Peng1990.SMP.simple_condExp_cov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:08:04.258671+00:00
-- url     : https://prove2.me/submissions/39b8ea72-f2ca-4d19-b868-881043629cb4

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_4b.hex_e0.Thm_Peng1990_SMP_bm_increment_iIndep
import Theorems.hex_f7.hex_cd.Thm_Peng1990_SMP_bm_increment_law
import Theorems.hex_3f.hex_a8.Thm_Peng1990_SMP_bm_indep_increment
import Theorems.hex_b5.hex_75.Thm_Peng1990_SMP_bm_measurable_filtration
import Theorems.hex_bc.hex_ec.Thm_Peng1990_SMP_bm_progressive_version

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

namespace Step
open Finset

noncomputable def gF (v : ℝ) : ℝ → ℝ := fun t => Real.exp (v * t ^ 2 / 2)

lemma gF_contDiff (v : ℝ) : ContDiff ℝ ⊤ (gF v) := by unfold gF; fun_prop

lemma gF_diff (v : ℝ) (n : ℕ) : Differentiable ℝ (iteratedDeriv n (gF v)) :=
  (gF_contDiff v).differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top _)

lemma gF_d1 (v : ℝ) : iteratedDeriv 1 (gF v) = fun t => v * t * gF v t := by
  rw [iteratedDeriv_one]; ext t; unfold gF
  rw [_root_.deriv_exp (by fun_prop)]
  simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id,
    DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul, deriv_fun_pow,
    Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
  push_cast; ring

lemma gF_rec (v : ℝ) (n : ℕ) : iteratedDeriv (n + 2) (gF v) =
    fun t => v * t * iteratedDeriv (n + 1) (gF v) t + v * (n + 1) * iteratedDeriv n (gF v) t := by
  induction n with
  | zero =>
    ext t; rw [iteratedDeriv_succ]; conv_lhs => rw [gF_d1]
    have h1 : HasDerivAt (gF v) (iteratedDeriv 1 (gF v) t) t := by
      rw [iteratedDeriv_one]; exact ((gF_contDiff v).differentiable (by simp) t).hasDerivAt
    have : HasDerivAt (fun t => v * t * gF v t) (v * 1 * gF v t + v * t * iteratedDeriv 1 (gF v) t) t :=
      ((hasDerivAt_id t).const_mul v).mul h1
    rw [this.deriv, iteratedDeriv_zero]; ring
  | succ n ih =>
    ext t
    have h1 : ∀ m, HasDerivAt (iteratedDeriv m (gF v)) (iteratedDeriv (m+1) (gF v) t) t := by
      intro m; rw [iteratedDeriv_succ]; exact (gF_diff v m t).hasDerivAt
    have := (((hasDerivAt_id t).const_mul v).mul (h1 (n+1))).add ((h1 n).const_mul (v * (n + 1)))
    have hd := this.congr_of_eventuallyEq (f₁ := iteratedDeriv (n+2) (gF v))
      (Filter.Eventually.of_forall fun y => by rw [ih]; rfl)
    have e := iteratedDeriv_succ (n := n + 2) (f := gF v)
    rw [show n + 1 + 2 = n + 2 + 1 by ring, e, hd.deriv]; simp only [id]; push_cast; ring

lemma gF_at0 (v : ℝ) (j : ℕ) : iteratedDeriv (2 * j) (gF v) 0 = v ^ j * (Nat.doubleFactorial (2 * j - 1) : ℕ) ∧
    iteratedDeriv (2 * j + 1) (gF v) 0 = 0 := by
  induction j with
  | zero =>
    refine ⟨by simp [gF], ?_⟩
    rw [gF_d1]; simp
  | succ j ih =>
    have e1 : 2 * (j + 1) = 2 * j + 2 := by ring
    have e2 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by ring
    constructor
    · rw [e1, gF_rec]; simp only [mul_zero, zero_mul, zero_add]; rw [ih.1]
      rcases j with _ | j
      · simp
      · have : 2 * (j + 1) + 2 - 1 = (2 * (j + 1) - 1) + 2 := by omega
        rw [this, Nat.doubleFactorial_add_two]; push_cast
        have h3 : ((2 * (j + 1) - 1 : ℕ) : ℝ) = 2 * j + 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [h3]; ring
    · rw [e2, gF_rec]; simp only [mul_zero, zero_mul, zero_add]; rw [ih.2]; ring

lemma gauss_moment (v : ℝ≥0) (m : ℕ) :
    ∫ x, x ^ m ∂(gaussianReal 0 v) = if Even m then (v : ℝ) ^ (m / 2) * (Nat.doubleFactorial (m - 1) : ℕ) else 0 := by
  have hmgf : mgf (fun x => x) (gaussianReal 0 v) = gF v := by
    rw [mgf_fun_id_gaussianReal]; ext t; simp [gF]
  have := iteratedDeriv_mgf_zero (X := fun x => x) (μ := gaussianReal 0 v) (by simp) m
  rw [hmgf] at this
  have e : ∫ x, x ^ m ∂(gaussianReal 0 v) = (gaussianReal 0 v)[(fun x : ℝ => x) ^ m] := by
    congr 1
  rw [e, ← this]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [if_pos (by simp), (gF_at0 v j).1]; congr 2; omega
  · rw [if_neg (by simp), (gF_at0 v j).2]

lemma coef_le_nat (k j : ℕ) (hj : j ≤ k) :
    Nat.choose (2 * k) (2 * j) * Nat.doubleFactorial (2 * j - 1) ≤
      Nat.choose k j * (2 * k ^ 2) ^ j := by
  have hpos : 0 < 2 ^ j * j.factorial := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have h2 : Nat.doubleFactorial (2 * j - 1) * (2 ^ j * j.factorial) = (2 * j).factorial := by
    rcases j with _ | j
    · simp
    · rw [← Nat.doubleFactorial_two_mul, show 2 * (j + 1) = (2 * j + 1) + 1 by ring,
        Nat.factorial_eq_mul_doubleFactorial]
      simp [mul_comm]
  calc Nat.choose (2 * k) (2 * j) * Nat.doubleFactorial (2 * j - 1) * (2 ^ j * j.factorial)
      = (2 * k).descFactorial (2 * j) := by
        rw [mul_assoc, h2, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    _ ≤ (2 * k) ^ (2 * j) := Nat.descFactorial_le_pow _ _
    _ = 1 * (2 * k ^ 2) ^ j * 2 ^ j := by
        rw [mul_pow, mul_pow, show (2:ℕ) ^ (2 * j) = 2 ^ j * 2 ^ j by rw [← pow_add]; ring_nf,
          show k ^ (2 * j) = (k ^ 2) ^ j by rw [← pow_mul]]; ring
    _ ≤ k.descFactorial j * (2 * k ^ 2) ^ j * 2 ^ j := by
        gcongr; exact Nat.descFactorial_pos.2 hj
    _ = Nat.choose k j * (2 * k ^ 2) ^ j * (2 ^ j * j.factorial) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring

lemma even_sum (f : ℕ → ℝ) (hf : ∀ m, ¬ Even m → f m = 0) (n : ℕ) :
    ∑ m ∈ range (2 * n + 1), f m = ∑ j ∈ range (n + 1), f (2 * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (n := n + 1), hf (2 * n + 1) (by simp)]
    ring_nf

noncomputable def gmom (v : ℝ) (m : ℕ) : ℝ :=
  if Even m then v ^ (m / 2) * (Nat.doubleFactorial (m - 1) : ℕ) else 0

lemma poly_ineq (k : ℕ) {v : ℝ} (hv : 0 ≤ v) (a b : ℝ) :
    ∑ m ∈ range (2 * k + 1), b ^ m * a ^ (2 * k - m) * (Nat.choose (2 * k) m : ℝ) * gmom v m ≤
      (a ^ 2 + 2 * k ^ 2 * v * b ^ 2) ^ k := by
  rw [even_sum _ (fun m hm => by simp [gmom, hm]) k, add_comm (a ^ 2), add_pow]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
  simp only [gmom, even_two_mul, if_true, Nat.mul_div_cancel_left _ two_pos]
  have hc := coef_le_nat k j hj'
  have hc' : (Nat.choose (2 * k) (2 * j) : ℝ) * (Nat.doubleFactorial (2 * j - 1) : ℕ) ≤
      Nat.choose k j * (2 * k ^ 2) ^ j := by exact_mod_cast hc
  have e1 : b ^ (2 * j) = (b ^ 2) ^ j := by rw [pow_mul]
  have e2 : a ^ (2 * k - 2 * j) = (a ^ 2) ^ (k - j) := by rw [← pow_mul]; congr 1; omega
  rw [e1, e2, mul_pow, mul_pow]
  have hb : 0 ≤ (b ^ 2) ^ j := by positivity
  have ha : 0 ≤ (a ^ 2) ^ (k - j) := by positivity
  have hvj : 0 ≤ v ^ j := pow_nonneg hv j
  calc (b ^ 2) ^ j * (a ^ 2) ^ (k - j) * (Nat.choose (2 * k) (2 * j) : ℝ) *
        (v ^ j * (Nat.doubleFactorial (2 * j - 1) : ℕ))
      = ((b ^ 2) ^ j * (a ^ 2) ^ (k - j) * v ^ j) *
          ((Nat.choose (2 * k) (2 * j) : ℝ) * (Nat.doubleFactorial (2 * j - 1) : ℕ)) := by ring
    _ ≤ ((b ^ 2) ^ j * (a ^ 2) ^ (k - j) * v ^ j) * (Nat.choose k j * (2 * k ^ 2) ^ j) := by
        gcongr
    _ = _ := by ring

section Mink
variable {P : Measure Ω}
lemma real_minkowski {f g : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hfm : AEMeasurable f P) (hgm : AEMeasurable g P) {k : ℕ} (hk : 1 ≤ k)
    (hf : Integrable (fun ω => f ω ^ k) P) (hg : Integrable (fun ω => g ω ^ k) P) :
    (∫ ω, (f ω + g ω) ^ k ∂P) ^ (1 / (k : ℝ)) ≤
      (∫ ω, f ω ^ k ∂P) ^ (1 / (k : ℝ)) + (∫ ω, g ω ^ k ∂P) ^ (1 / (k : ℝ)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have key := ENNReal.lintegral_Lp_add_le (μ := P) (f := fun ω => ENNReal.ofReal (f ω))
    (g := fun ω => ENNReal.ofReal (g ω)) hfm.ennreal_ofReal hgm.ennreal_ofReal hk'
  have conv : ∀ h : Ω → ℝ, (∀ ω, 0 ≤ h ω) →
      ∫⁻ ω, ENNReal.ofReal (h ω) ^ (k : ℝ) ∂P = ∫⁻ ω, ENNReal.ofReal (h ω ^ k) ∂P := by
    intro h hh; congr 1; ext ω
    rw [ENNReal.ofReal_rpow_of_nonneg (hh ω) (by positivity), Real.rpow_natCast]
  simp only [Pi.add_apply] at key
  have key2 : ∫⁻ a, (ENNReal.ofReal (f a) + ENNReal.ofReal (g a)) ^ (k : ℝ) ∂P =
      ∫⁻ a, ENNReal.ofReal (f a + g a) ^ (k : ℝ) ∂P := by
    congr 1; ext a; rw [ENNReal.ofReal_add (hf0 a) (hg0 a)]
  rw [key2] at key
  rw [conv _ (fun ω => add_nonneg (hf0 ω) (hg0 ω)), conv _ hf0, conv _ hg0] at key
  have If := ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun ω => by
    simp only [Pi.zero_apply]; exact pow_nonneg (hf0 ω) k)
  have Ig := ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun ω => by
    simp only [Pi.zero_apply]; exact pow_nonneg (hg0 ω) k)
  rw [← If, ← Ig] at key
  have hpos : (0 : ℝ) ≤ 1 / k := by positivity
  have hA : 0 ≤ (∫ ω, f ω ^ k ∂P) ^ (1 / (k : ℝ)) :=
    Real.rpow_nonneg (integral_nonneg fun ω => pow_nonneg (hf0 ω) k) _
  have hB' : 0 ≤ (∫ ω, g ω ^ k ∂P) ^ (1 / (k : ℝ)) :=
    Real.rpow_nonneg (integral_nonneg fun ω => pow_nonneg (hg0 ω) k) _
  rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω => pow_nonneg (hf0 ω) k) hpos,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω => pow_nonneg (hg0 ω) k) hpos,
    ← ENNReal.ofReal_add hA hB'] at key
  have hL : ∫ ω, (f ω + g ω) ^ k ∂P =
      (∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ k) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => by
      simp only [Pi.zero_apply]; exact pow_nonneg (add_nonneg (hf0 ω) (hg0 ω)) k)
      ((hfm.add hgm).pow_const k).aestronglyMeasurable
  rw [hL, ENNReal.toReal_rpow]
  calc ((∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ k) ∂P) ^ (1 / (k : ℝ))).toReal
      ≤ (ENNReal.ofReal ((∫ ω, f ω ^ k ∂P) ^ (1 / (k : ℝ)) +
          (∫ ω, g ω ^ k ∂P) ^ (1 / (k : ℝ)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top key
    _ = _ := ENNReal.toReal_ofReal (add_nonneg hA hB')

end Mink
lemma abs_pow_mul_le (x y : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    |x| ^ m * |y| ^ (n - m) ≤ |x| ^ n + |y| ^ n := by
  set c := max |x| |y|
  have h1 : |x| ^ m ≤ c ^ m := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) m
  have h2 : |y| ^ (n - m) ≤ c ^ (n - m) := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
  have h3 : c ^ n ≤ |x| ^ n + |y| ^ n := by
    show (max |x| |y|) ^ n ≤ _
    rcases max_cases |x| |y| with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; have := pow_nonneg (abs_nonneg y) n; linarith
    · rw [h]; have := pow_nonneg (abs_nonneg x) n; linarith
  calc |x| ^ m * |y| ^ (n - m) ≤ c ^ m * c ^ (n - m) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = c ^ n := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := h3

lemma abs_add_pow_le (x y : ℝ) (n : ℕ) : |x + y| ^ n ≤ 2 ^ n * (|x| ^ n + |y| ^ n) := by
  set c := max |x| |y|
  have h0 : |x + y| ≤ 2 * c := by
    have := abs_add_le x y
    have := le_max_left |x| |y|; have := le_max_right |x| |y|; linarith
  have h3 : c ^ n ≤ |x| ^ n + |y| ^ n := by
    show (max |x| |y|) ^ n ≤ _
    rcases max_cases |x| |y| with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; have := pow_nonneg (abs_nonneg y) n; linarith
    · rw [h]; have := pow_nonneg (abs_nonneg x) n; linarith
  calc |x + y| ^ n ≤ (2 * c) ^ n := pow_le_pow_left₀ (abs_nonneg _) h0 n
    _ = 2 ^ n * c ^ n := mul_pow _ _ _
    _ ≤ _ := by gcongr

lemma tele_nat (f : ℕ → ℝ) {n p q : ℕ} (hpq : p ≤ q) (hq : q ≤ n) :
    ∑ i ∈ range n, (if p ≤ i ∧ i + 1 ≤ q then f (i + 1) - f i else 0) = f q - f p := by
  rw [← Finset.sum_filter]
  have : (range n).filter (fun i => p ≤ i ∧ i + 1 ≤ q) = Ico p q := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sub _ hpq, Finset.sum_range_sub, Finset.sum_range_sub]; ring

lemma tele_e {n : ℕ} {e : Fin (n + 1) → ℝ≥0} (he : StrictMono e) (g : ℝ≥0 → ℝ) {a b : ℝ≥0}
    (ha : a ∈ Set.range e) (hb : b ∈ Set.range e) (hab : a ≤ b) :
    g b - g a = ∑ i : Fin n, if a < e i.succ ∧ e i.succ ≤ b then
      g (e i.succ) - g (e i.castSucc) else 0 := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  have hpq : p ≤ q := he.le_iff_le.1 hab
  set f : ℕ → ℝ := fun m => g (e ⟨min m n, by omega⟩) with hfdef
  have hf : ∀ i : Fin (n + 1), f i = g (e i) := fun i =>
    congrArg (fun x => g (e x)) (Fin.ext (min_eq_left (Nat.lt_succ_iff.1 i.2)))
  rw [← hf p, ← hf q, ← tele_nat f (Fin.le_iff_val_le_val.1 hpq) (Nat.lt_succ_iff.1 q.2),
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  have h1 : e p < e i.succ ↔ (p : ℕ) ≤ i := by
    rw [he.lt_iff_lt, Fin.lt_iff_val_lt_val]; simp only [Fin.val_succ]
    constructor <;> intro <;> omega
  have h2 : e i.succ ≤ e q ↔ (i : ℕ) + 1 ≤ q := by
    rw [he.le_iff_le, Fin.le_iff_val_le_val]; simp only [Fin.val_succ]
  have h3 : f ((i : ℕ) + 1) = g (e i.succ) := by
    rw [show ((i : ℕ) + 1) = ((i.succ : Fin (n + 1)) : ℕ) by simp, hf]
  have h4 : f (i : ℕ) = g (e i.castSucc) := by
    rw [show (i : ℕ) = ((i.castSucc : Fin (n + 1)) : ℕ) by simp, hf]
  simp only [h1, h2, h3, h4]

lemma le_cs_of_lt_succ {n : ℕ} {e : Fin (n + 1) → ℝ≥0} (he : StrictMono e) {x : ℝ≥0}
    (hx : x ∈ Set.range e) (i : Fin n) (h : x < e i.succ) : x ≤ e i.castSucc := by
  obtain ⟨p, rfl⟩ := hx
  rw [he.lt_iff_lt, Fin.lt_iff_val_lt_val] at h
  rw [he.le_iff_le, Fin.le_iff_val_le_val]
  simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢; omega

lemma succ_le_of_cs_lt {n : ℕ} {e : Fin (n + 1) → ℝ≥0} (he : StrictMono e) {x : ℝ≥0}
    (hx : x ∈ Set.range e) (i : Fin n) (h : e i.castSucc < x) : e i.succ ≤ x := by
  obtain ⟨p, rfl⟩ := hx
  rw [he.lt_iff_lt, Fin.lt_iff_val_lt_val] at h
  rw [he.le_iff_le, Fin.le_iff_val_le_val]
  simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢; omega

lemma cells_disj {n : ℕ} {e : Fin (n + 1) → ℝ≥0} (he : StrictMono e) (r : ℝ≥0) (i i' : Fin n)
    (hi : e i.castSucc < r ∧ r ≤ e i.succ) (hi' : e i'.castSucc < r ∧ r ≤ e i'.succ) :
    i = i' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : e i.succ ≤ e i'.castSucc := he.monotone (by
      rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.val_castSucc]
      exact Fin.lt_iff_val_lt_val.1 h)
    exact absurd (hi'.1.trans_le hi.2) (not_lt.2 this)
  · have : e i'.succ ≤ e i.castSucc := he.monotone (by
      rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.val_castSucc]
      exact Fin.lt_iff_val_lt_val.1 h)
    exact absurd (hi.1.trans_le hi'.2) (not_lt.2 this)

lemma sum_ite_unique {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i i', p i → p i' → i = i') (a : Fin n → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    f (∑ i, if p i then a i else 0) = ∑ i, if p i then f (a i) else 0 := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    have hz : ∀ (b : Fin n → ℝ), (∑ i', if p i' then b i' else 0) = b i := fun b =>
      (Finset.sum_eq_single_of_mem i (mem_univ _) (fun i' _ hne => if_neg
        (fun h' => hne (hp _ _ h' hi)))).trans (if_pos hi)
    rw [hz, hz]
  · push Not at h
    simp only [h, if_false, sum_const_zero, hf]

lemma sum_ite_unique_mul {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i i', p i → p i' → i = i') (a b : Fin n → ℝ) :
    (∑ i, if p i then a i else 0) * (∑ i, if p i then b i else 0) =
      ∑ i, if p i then a i * b i else 0 := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    have hz : ∀ (b : Fin n → ℝ), (∑ i', if p i' then b i' else 0) = b i := fun b =>
      (Finset.sum_eq_single_of_mem i (mem_univ _) (fun i' _ hne => if_neg
        (fun h' => hne (hp _ _ h' hi)))).trans (if_pos hi)
    rw [hz, hz, hz]
  · push Not at h
    simp only [h, if_false, sum_const_zero, mul_zero]

lemma exists_refine (S : Finset ℝ≥0) (hS : S.Nonempty) :
    ∃ n, ∃ e : Fin (n + 1) → ℝ≥0, StrictMono e ∧ Set.range e = ↑S := by
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by have := hS.card_pos; omega⟩
  exact ⟨n, fun i => S.orderEmbOfFin hn i, (S.orderEmbOfFin hn).strictMono,
    Finset.range_orderEmbOfFin S hn⟩

lemma ind_cell {a b s : ℝ≥0} (hab : a ≤ b) (x : ℝ) :
    (if a < s ∧ s ≤ b then x else 0) =
      x * ((if s ≤ b then (1 : ℝ) else 0) - (if s ≤ a then (1 : ℝ) else 0)) := by
  by_cases h1 : s ≤ a
  · have h2 : s ≤ b := h1.trans hab
    simp [h1, h2, not_lt.2 h1]
  · by_cases h2 : s ≤ b
    · simp [h1, h2, lt_of_not_ge h1]
    · simp [h1, h2]

section Refine
variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}

lemma refine_sum (H : SimpleIntegrand 𝓕 P T) {n : ℕ} {e : Fin (n + 1) → ℝ≥0}
    (he : StrictMono e) (hH : ∀ k, H.t k ∈ Set.range e) (g : ℝ≥0 → ℝ) (ω : Ω) :
    ∑ k : Fin H.r, H.ξ k ω * (g (H.t k.succ) - g (H.t k.castSucc)) =
      ∑ i : Fin n, H.eval (e i.succ) ω * (g (e i.succ) - g (e i.castSucc)) := by
  have : ∀ k : Fin H.r, H.ξ k ω * (g (H.t k.succ) - g (H.t k.castSucc)) =
      ∑ i : Fin n, if H.t k.castSucc < e i.succ ∧ e i.succ ≤ H.t k.succ then
        H.ξ k ω * (g (e i.succ) - g (e i.castSucc)) else 0 := by
    intro k
    rw [tele_e he g (hH _) (hH _) (H.mono (k.castSucc_lt_succ).le), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl fun k _ => this k, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [SimpleIntegrand.eval, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

lemma eval_cells (H : SimpleIntegrand 𝓕 P T) {n : ℕ} {e : Fin (n + 1) → ℝ≥0}
    (he : StrictMono e) (hH : ∀ k, H.t k ∈ Set.range e) (s : ℝ≥0) (ω : Ω) :
    H.eval s ω = ∑ i : Fin n, if e i.castSucc < s ∧ s ≤ e i.succ then
      H.eval (e i.succ) ω else 0 := by
  set g : ℝ≥0 → ℝ := fun x => if s ≤ x then 1 else 0 with hg
  have h1 : H.eval s ω = ∑ k, H.ξ k ω * (g (H.t k.succ) - g (H.t k.castSucc)) := by
    simp only [SimpleIntegrand.eval]
    refine sum_congr rfl fun k _ => ?_
    exact ind_cell (H.mono (k.castSucc_lt_succ).le) _
  rw [h1, refine_sum H he hH g ω]
  refine sum_congr rfl fun i _ => ?_
  exact (ind_cell (he (i.castSucc_lt_succ)).le _).symm

lemma eval_meas_cell (H : SimpleIntegrand 𝓕 P T) {n : ℕ} {e : Fin (n + 1) → ℝ≥0}
    (he : StrictMono e) (hH : ∀ k, H.t k ∈ Set.range e) (i : Fin n) :
    StronglyMeasurable[𝓕 (e i.castSucc)] (H.eval (e i.succ)) := by
  show StronglyMeasurable[𝓕 (e i.castSucc)] (fun ω => ∑ k : Fin H.r,
    if H.t k.castSucc < e i.succ ∧ e i.succ ≤ H.t k.succ then H.ξ k ω else 0)
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_
  by_cases h : H.t k.castSucc < e i.succ ∧ e i.succ ≤ H.t k.succ
  · simp only [if_pos h]
    exact (H.meas k).mono (𝓕.mono (le_cs_of_lt_succ he (hH _) i h.1))
  · simp only [if_neg h]; exact stronglyMeasurable_const

lemma eval_measurable (H : SimpleIntegrand 𝓕 P T) (s : ℝ≥0) : Measurable (H.eval s) := by
  show Measurable (fun ω => ∑ k : Fin H.r,
    if H.t k.castSucc < s ∧ s ≤ H.t k.succ then H.ξ k ω else 0)
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  by_cases h : H.t k.castSucc < s ∧ s ≤ H.t k.succ
  · simp only [if_pos h]
    exact ((H.meas k).mono (𝓕.le _)).measurable
  · simp only [if_neg h]; exact measurable_const

lemma xi_measurable (H : SimpleIntegrand 𝓕 P T) (k : Fin H.r) : Measurable (H.ξ k) :=
  ((H.meas k).mono (𝓕.le _)).measurable

lemma eval_memLp (H : SimpleIntegrand 𝓕 P T) {q : ℝ≥0∞} (hq : ∀ k, MemLp (H.ξ k) q P)
    (s : ℝ≥0) : MemLp (H.eval s) q P := by
  show MemLp (fun ω => ∑ k : Fin H.r,
    if H.t k.castSucc < s ∧ s ≤ H.t k.succ then H.ξ k ω else 0) q P
  refine memLp_finsetSum (f := fun k ω =>
    if H.t k.castSucc < s ∧ s ≤ H.t k.succ then H.ξ k ω else 0) _ fun k _ => ?_
  by_cases h : H.t k.castSucc < s ∧ s ≤ H.t k.succ
  · simp only [if_pos h]; exact hq k
  · simp only [if_neg h]; exact MemLp.zero

lemma xi_memLp2 (H : SimpleIntegrand 𝓕 P T) (k : Fin H.r) : MemLp (H.ξ k) 2 P := by
  rw [memLp_two_iff_integrable_sq (xi_measurable H k).aestronglyMeasurable]
  refine ⟨((xi_measurable H k).pow_const 2).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, enorm_pow] using H.sq k

lemma lintegral_sq_of_memLp {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P < ⊤ := by
  have := ((memLp_two_iff_integrable_sq hf.1).1 hf).2
  simpa [HasFiniteIntegral, enorm_pow] using this

lemma incr_cells (H : SimpleIntegrand 𝓕 P T) {n : ℕ} {e : Fin (n + 1) → ℝ≥0}
    (he : StrictMono e) (hH : ∀ k, H.t k ∈ Set.range e) {s t : ℝ≥0} (hs : s ∈ Set.range e)
    (ht : t ∈ Set.range e) (hst : s ≤ t) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    H.integral W t ω - H.integral W s ω = ∑ i : Fin n,
      if s ≤ e i.castSucc ∧ e i.succ ≤ t then
        H.eval (e i.succ) ω * (W (e i.succ) ω - W (e i.castSucc) ω) else 0 := by
  set h : ℝ≥0 → ℝ := fun x => W (min x t) ω - W (min x s) ω with hh
  have h1 : H.integral W t ω - H.integral W s ω =
      ∑ k, H.ξ k ω * (h (H.t k.succ) - h (H.t k.castSucc)) := by
    simp only [SimpleIntegrand.integral, ← sum_sub_distrib, hh]
    refine sum_congr rfl fun k _ => ?_; ring
  rw [h1, refine_sum H he hH h ω]
  refine sum_congr rfl fun i _ => ?_
  have hlt := he (i.castSucc_lt_succ)
  by_cases hc : s ≤ e i.castSucc ∧ e i.succ ≤ t
  · rw [if_pos hc]
    simp only [hh, min_eq_left hc.2, min_eq_left (hlt.le.trans hc.2), min_eq_right hc.1,
      min_eq_right (hc.1.trans hlt.le)]
    ring
  · rw [if_neg hc]
    rcases not_and_or.1 hc with h2 | h2
    · have h3 := succ_le_of_cs_lt he hs i (lt_of_not_ge h2)
      simp only [hh, min_eq_left (h3.trans hst), min_eq_left ((hlt.le.trans h3).trans hst),
        min_eq_left h3, min_eq_left (hlt.le.trans h3)]
      ring
    · have h3 := le_cs_of_lt_succ he ht i (lt_of_not_ge h2)
      simp only [hh, min_eq_right (h3.trans hlt.le), min_eq_right h3,
        min_eq_right ((hst.trans h3).trans hlt.le), min_eq_right (hst.trans h3)]
      ring

end Refine

lemma step_integral {n : ℕ} {e : Fin (n + 1) → ℝ≥0} (he : StrictMono e) {s t : ℝ≥0}
    (hs : s ∈ Set.range e) (ht : t ∈ Set.range e) (hst : s ≤ t) (φ : ℝ≥0 → ℝ) (a : Fin n → ℝ)
    (hφ : ∀ r : ℝ≥0, s < r → r ≤ t →
      φ r = ∑ i : Fin n, if e i.castSucc < r ∧ r ≤ e i.succ then a i else 0) :
    ∫ r in Set.Ioc (s : ℝ) t, φ r.toNNReal =
      ∑ i : Fin n, if s ≤ e i.castSucc ∧ e i.succ ≤ t then
        ((e i.succ : ℝ) - e i.castSucc) * a i else 0 := by
  have h1 : ∫ r in Set.Ioc (s : ℝ) t, φ r.toNNReal = ∫ r in Set.Ioc (s : ℝ) t,
      ∑ i : Fin n, (Set.Ioc (e i.castSucc : ℝ) (e i.succ)).indicator (fun _ => a i) r := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg s).trans hr.1.le
    have hsr : s < r.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hr.1
    have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [hφ _ hsr hrt]
    refine sum_congr rfl fun i _ => ?_
    simp only [Set.indicator_apply, Set.mem_Ioc, Real.lt_toNNReal_iff_coe_lt,
      Real.toNNReal_le_iff_le_coe]
  rw [h1, integral_finset_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
      Set.Ioc_inter_Ioc, Real.volume_real_Ioc, smul_eq_mul]
    have hlt : (e i.castSucc : ℝ) < e i.succ := by exact_mod_cast he (i.castSucc_lt_succ)
    by_cases hc : s ≤ e i.castSucc ∧ e i.succ ≤ t
    · rw [if_pos hc]
      have h2 : (s : ℝ) ≤ e i.castSucc := by exact_mod_cast hc.1
      have h3 : (e i.succ : ℝ) ≤ t := by exact_mod_cast hc.2
      rw [max_eq_left h2, min_eq_left h3, max_eq_left (by linarith)]
    · rw [if_neg hc]
      have : min (e i.succ : ℝ) t - max (e i.castSucc : ℝ) s ≤ 0 := by
        rcases not_and_or.1 hc with h2 | h2
        · have h3 : (e i.succ : ℝ) ≤ s := by
            exact_mod_cast succ_le_of_cs_lt he hs i (lt_of_not_ge h2)
          have := min_le_left (e i.succ : ℝ) t; have := le_max_right (e i.castSucc : ℝ) s
          linarith
        · have h3 : (t : ℝ) ≤ e i.castSucc := by
            exact_mod_cast le_cs_of_lt_succ he ht i (lt_of_not_ge h2)
          have := min_le_right (e i.succ : ℝ) t; have := le_max_left (e i.castSucc : ℝ) s
          linarith
      rw [max_eq_right this, zero_mul]
  · intro i _
    exact (integrable_const (a i)).indicator measurableSet_Ioc

section Sq
variable {P : Measure Ω}

lemma int_mul_of_sq {f g : Ω → ℝ} (hf : Integrable (fun ω => f ω ^ 2) P)
    (hg : Integrable (fun ω => g ω ^ 2) P) (hm : AEStronglyMeasurable (fun ω => f ω * g ω) P) :
    Integrable (fun ω => f ω * g ω) P :=
  (hf.add hg).mono' hm (Eventually.of_forall fun ω => by
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω), abs_nonneg (f ω),
      abs_nonneg (g ω)])

lemma sm_pow {m : MeasurableSpace Ω} {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) (n : ℕ) :
    StronglyMeasurable[m] (fun ω => f ω ^ n) := hf.pow n

lemma sm_mul {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hg : StronglyMeasurable[m] g) : StronglyMeasurable[m] (fun ω => f ω * g ω) := hf.mul hg

lemma sm_sub {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hg : StronglyMeasurable[m] g) : StronglyMeasurable[m] (fun ω => f ω - g ω) := hf.sub hg

lemma sm_add {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hg : StronglyMeasurable[m] g) : StronglyMeasurable[m] (fun ω => f ω + g ω) := hf.add hg

end Sq

lemma gmom_one (v : ℝ) : gmom v 1 = 0 := by simp [gmom]

lemma gmom_two (v : ℝ) : gmom v 2 = v := by simp [gmom, Nat.doubleFactorial]

noncomputable def psumR {n : ℕ} (x : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < m then x i else 0

lemma psumR_zero {n : ℕ} (x : Fin n → ℝ) : psumR x 0 = 0 := by simp [psumR]

lemma psumR_full {n : ℕ} (x : Fin n → ℝ) : psumR x n = ∑ i, x i := by
  simp only [psumR, Fin.is_lt, if_true]

lemma psumR_succ {n : ℕ} (x : Fin n → ℝ) {m : ℕ} (hm : m < n) :
    psumR x (m + 1) = psumR x m + x ⟨m, hm⟩ := by
  have : ∀ i : Fin n, (if (i : ℕ) < m + 1 then x i else 0) =
      (if (i : ℕ) < m then x i else 0) + (if i = ⟨m, hm⟩ then x i else 0) := by
    intro i
    rcases lt_trichotomy (i : ℕ) m with h | h | h
    · have h3 : i ≠ ⟨m, hm⟩ := fun e => by rw [e] at h; exact lt_irrefl _ h
      simp [h, Nat.lt_succ_of_lt h, h3]
    · have h3 : i = ⟨m, hm⟩ := Fin.ext h
      subst h3; simp
    · have h1 : ¬ (i : ℕ) < m + 1 := by omega
      have h2 : ¬ (i : ℕ) < m := by omega
      have h3 : i ≠ ⟨m, hm⟩ := fun e => by rw [e] at h; exact lt_irrefl _ h
      simp [h1, h2, h3]
  simp only [psumR]
  rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]

lemma sum_ite_unique_fun {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i i', p i → p i' → i = i') (a : Fin n → Ω → ℝ) (F : (Ω → ℝ) → ℝ)
    (hF : F (fun _ => 0) = 0) :
    F (fun ω => ∑ i, if p i then a i ω else 0) = ∑ i, if p i then F (a i) else 0 := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    have hz : ∀ (b : Fin n → ℝ), (∑ i', if p i' then b i' else 0) = b i := fun b =>
      (Finset.sum_eq_single_of_mem i (mem_univ _) (fun i' _ hne => if_neg
        (fun h' => hne (hp _ _ h' hi)))).trans (if_pos hi)
    have h1 : (fun ω => ∑ i, if p i then a i ω else 0) = a i := funext fun ω => hz (fun i => a i ω)
    rw [h1, hz]
  · push Not at h
    simp only [h, if_false, sum_const_zero, hF]

section BM
variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma bc_measurable (hB : IsStdBrownian P B) (s : ℝ≥0) (j : Fin d) :
    Measurable (fun ω => B s ω j) := (measurable_pi_apply j).comp (hB.meas s)

lemma bc_sm (hB : IsStdBrownian P B) {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) :
    StronglyMeasurable[brownianFiltration hB t] (fun ω => B s ω j) :=
  ((measurable_pi_apply j).comp (bm_measurable_filtration hB hst).measurable).stronglyMeasurable

lemma indep_incr (hB : IsStdBrownian P B) {a b : ℝ≥0} (hab : a ≤ b) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[brownianFiltration hB a] Y) (φ : (Fin d → ℝ) → ℝ)
    (hφ : Measurable φ) : IndepFun Y (fun ω => φ (B b ω - B a ω)) P := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (bm_indep_increment hB hab) hY.measurable.comap_le) ?_
  exact (hφ.comp (comap_measurable (fun ω => B b ω - B a ω))).comap_le

lemma incr_moment (hB : IsStdBrownian P B) {a b : ℝ≥0} (hab : a ≤ b) (j : Fin d) (m : ℕ) :
    Integrable (fun ω => (B b ω j - B a ω j) ^ m) P ∧
    ∫ ω, (B b ω j - B a ω j) ^ m ∂P = gmom ((b : ℝ) - a) m := by
  have hl := bm_increment_law hB hab j
  have hmem : MemLp id m (P.map (fun ω => B b ω j - B a ω j)) := by
    rw [hl.map_eq]; exact memLp_id_gaussianReal' m (ENNReal.natCast_ne_top m)
  have hmem' : MemLp (fun ω => B b ω j - B a ω j) m P := hmem.comp_of_map hl.aemeasurable
  refine ⟨?_, ?_⟩
  · refine (hmem'.integrable_norm_pow').mono' ?_ ?_
    · exact (((bc_measurable hB b j).sub (bc_measurable hB a j)).pow_const m).aestronglyMeasurable
    · exact Eventually.of_forall fun ω => by simp [norm_pow]
  · have := hl.integral_comp (f := fun x : ℝ => x ^ m) (continuous_pow m).aestronglyMeasurable
    simp only [Function.comp_def] at this
    rw [this, gauss_moment]
    simp only [gmom, NNReal.coe_sub hab]

lemma indep_prod_integrable (hB : IsStdBrownian P B) {a b : ℝ≥0} (hab : a ≤ b) (j : Fin d)
    {Y : Ω → ℝ} (hY : StronglyMeasurable[brownianFiltration hB a] Y) (hYi : Integrable Y P)
    (m : ℕ) :
    Integrable (fun ω => Y ω * (B b ω j - B a ω j) ^ m) P ∧
    ∫ ω, Y ω * (B b ω j - B a ω j) ^ m ∂P = (∫ ω, Y ω ∂P) * gmom ((b : ℝ) - a) m := by
  have hind : IndepFun Y (fun ω => (B b ω j - B a ω j) ^ m) P :=
    indep_incr hB hab hY (fun x => (x j) ^ m) (by fun_prop)
  obtain ⟨hi, he⟩ := incr_moment hB hab j m
  refine ⟨hind.integrable_mul hYi hi, ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral hYi.aestronglyMeasurable hi.aestronglyMeasurable, he]

lemma incr_cross (hB : IsStdBrownian P B) {a b : ℝ≥0} (hab : a ≤ b) (j j' : Fin d) :
    Integrable (fun ω => (B b ω j - B a ω j) * (B b ω j' - B a ω j')) P ∧
    ∫ ω, (B b ω j - B a ω j) * (B b ω j' - B a ω j') ∂P =
      if j = j' then (b : ℝ) - a else 0 := by
  have hm : ∀ j, Measurable (fun ω => B b ω j - B a ω j) := fun j =>
    (bc_measurable hB b j).sub (bc_measurable hB a j)
  refine ⟨int_mul_of_sq (incr_moment hB hab j 2).1 (incr_moment hB hab j' 2).1
    ((hm j).mul (hm j')).aestronglyMeasurable, ?_⟩
  split_ifs with h
  · subst h
    have := (incr_moment hB hab j 2).2
    rw [gmom_two] at this
    rw [← this]; congr 1; ext ω; ring
  · have hi : IndepFun (fun ω => B b ω j - B a ω j) (fun ω => B b ω j' - B a ω j') P :=
      (bm_increment_iIndep hB hab).indepFun h
    rw [hi.integral_fun_mul_eq_mul_integral (hm j).aestronglyMeasurable
      (hm j').aestronglyMeasurable]
    have := (incr_moment hB hab j 1).2
    simp only [pow_one, gmom_one] at this
    rw [this, zero_mul]

lemma sint_one (hB : IsStdBrownian P B) {a b : ℝ≥0} (hab : a ≤ b) (j : Fin d) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[brownianFiltration hB a] Y) (hYi : Integrable Y P) {A : Set Ω}
    (hA : MeasurableSet[brownianFiltration hB a] A) :
    ∫ ω in A, Y ω * (B b ω j - B a ω j) ∂P = 0 := by
  have hAm : MeasurableSet A := (brownianFiltration hB).le a A hA
  rw [← integral_indicator hAm]
  have e1 : A.indicator (fun ω => Y ω * (B b ω j - B a ω j)) =
      fun ω => A.indicator Y ω * (B b ω j - B a ω j) ^ 1 := by
    ext ω; by_cases h : ω ∈ A <;> simp [h]
  rw [e1, (indep_prod_integrable hB hab j (hY.indicator hA) (hYi.indicator hAm) 1).2, gmom_one,
    mul_zero]

lemma sint_two (hB : IsStdBrownian P B) {a b : ℝ≥0} (hab : a ≤ b) (j j' : Fin d) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[brownianFiltration hB a] Y) (hYi : Integrable Y P) :
    Integrable (fun ω => Y ω * ((B b ω j - B a ω j) * (B b ω j' - B a ω j'))) P ∧
    ∀ A, MeasurableSet[brownianFiltration hB a] A →
      ∫ ω in A, Y ω * ((B b ω j - B a ω j) * (B b ω j' - B a ω j')) ∂P =
        (∫ ω in A, Y ω ∂P) * (if j = j' then (b : ℝ) - a else 0) := by
  have hind : ∀ Y' : Ω → ℝ, StronglyMeasurable[brownianFiltration hB a] Y' →
      IndepFun Y' (fun ω => (B b ω j - B a ω j) * (B b ω j' - B a ω j')) P := fun Y' h =>
    indep_incr hB hab h (fun x => x j * x j') (by fun_prop)
  obtain ⟨hc1, hc2⟩ := incr_cross hB hab j j'
  refine ⟨(hind Y hY).integrable_mul hYi hc1, fun A hA => ?_⟩
  have hAm : MeasurableSet A := (brownianFiltration hB).le a A hA
  rw [← integral_indicator hAm, ← integral_indicator hAm]
  have e1 : A.indicator (fun ω => Y ω * ((B b ω j - B a ω j) * (B b ω j' - B a ω j'))) =
      fun ω => A.indicator Y ω * ((B b ω j - B a ω j) * (B b ω j' - B a ω j')) := by
    ext ω; by_cases h : ω ∈ A <;> simp [h]
  rw [e1, (hind _ (hY.indicator hA)).integral_fun_mul_eq_mul_integral
    (hYi.indicator hAm).aestronglyMeasurable hc1.aestronglyMeasurable, hc2]

lemma offdiag (hB : IsStdBrownian P B) {a b c' d' : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c')
    (hcd : c' ≤ d') {s : ℝ≥0} (hsa : s ≤ a) (j j' : Fin d) {U Z : Ω → ℝ}
    (hU : StronglyMeasurable[brownianFiltration hB a] U)
    (hZ : StronglyMeasurable[brownianFiltration hB c'] Z)
    (hU2 : Integrable (fun ω => U ω ^ 2) P) (hZ2 : Integrable (fun ω => Z ω ^ 2) P) :
    Integrable (fun ω => (U ω * (B b ω j - B a ω j)) * (Z ω * (B d' ω j' - B c' ω j'))) P ∧
    ∀ A, MeasurableSet[brownianFiltration hB s] A →
      ∫ ω in A, (U ω * (B b ω j - B a ω j)) * (Z ω * (B d' ω j' - B c' ω j')) ∂P = 0 := by
  have hF : ∀ {x y : ℝ≥0}, x ≤ y → brownianFiltration hB x ≤ brownianFiltration hB y :=
    fun h => (brownianFiltration hB).mono h
  have hD : StronglyMeasurable[brownianFiltration hB c'] (fun ω => B b ω j - B a ω j) :=
    sm_sub (bc_sm hB hbc j) (bc_sm hB (hab.trans hbc) j)
  have hY : StronglyMeasurable[brownianFiltration hB c']
      (fun ω => Z ω * (U ω * (B b ω j - B a ω j))) :=
    sm_mul hZ (sm_mul (hU.mono (hF (hab.trans hbc))) hD)
  have hUD2 : Integrable (fun ω => (U ω * (B b ω j - B a ω j)) ^ 2) P := by
    refine (indep_prod_integrable hB hab j (sm_pow hU 2) hU2 2).1.congr
      (Eventually.of_forall fun ω => ?_)
    simp only [mul_pow]
  have hYi : Integrable (fun ω => Z ω * (U ω * (B b ω j - B a ω j))) P :=
    int_mul_of_sq hZ2 hUD2 (hY.mono ((brownianFiltration hB).le c')).aestronglyMeasurable
  have e1 : (fun ω => (U ω * (B b ω j - B a ω j)) * (Z ω * (B d' ω j' - B c' ω j'))) =
      fun ω => (Z ω * (U ω * (B b ω j - B a ω j))) * (B d' ω j' - B c' ω j') := by
    ext ω; ring
  rw [e1]
  refine ⟨by simpa only [pow_one] using (indep_prod_integrable hB hcd j' hY hYi 1).1,
    fun A hA => ?_⟩
  exact sint_one hB hcd j' hY hYi (hF (hsa.trans (hab.trans hbc)) A hA)

lemma diag (hB : IsStdBrownian P B) {a b : ℝ≥0} (hab : a ≤ b) {s : ℝ≥0} (hsa : s ≤ a)
    (j j' : Fin d) {U Z : Ω → ℝ}
    (hU : StronglyMeasurable[brownianFiltration hB a] U)
    (hZ : StronglyMeasurable[brownianFiltration hB a] Z)
    (hU2 : Integrable (fun ω => U ω ^ 2) P) (hZ2 : Integrable (fun ω => Z ω ^ 2) P) :
    Integrable (fun ω => (U ω * (B b ω j - B a ω j)) * (Z ω * (B b ω j' - B a ω j'))) P ∧
    ∀ A, MeasurableSet[brownianFiltration hB s] A →
      ∫ ω in A, (U ω * (B b ω j - B a ω j)) * (Z ω * (B b ω j' - B a ω j')) ∂P =
        (∫ ω in A, U ω * Z ω ∂P) * (if j = j' then (b : ℝ) - a else 0) := by
  have hY : StronglyMeasurable[brownianFiltration hB a] (fun ω => U ω * Z ω) := sm_mul hU hZ
  have hYi : Integrable (fun ω => U ω * Z ω) P :=
    int_mul_of_sq hU2 hZ2 (hY.mono ((brownianFiltration hB).le a)).aestronglyMeasurable
  have e1 : (fun ω => (U ω * (B b ω j - B a ω j)) * (Z ω * (B b ω j' - B a ω j'))) =
      fun ω => (U ω * Z ω) * ((B b ω j - B a ω j) * (B b ω j' - B a ω j')) := by
    ext ω; ring
  rw [e1]
  obtain ⟨h1, h2⟩ := sint_two hB hab j j' hY hYi
  exact ⟨h1, fun A hA => h2 A ((brownianFiltration hB).mono hsa A hA)⟩

lemma pair_term (hB : IsStdBrownian P B) {n : ℕ} {e : Fin (n + 1) → ℝ≥0} (he : StrictMono e)
    {s t : ℝ≥0} (j j' : Fin d) (η η' : Fin n → Ω → ℝ)
    (hη : ∀ i, StronglyMeasurable[brownianFiltration hB (e i.castSucc)] (η i))
    (hη' : ∀ i, StronglyMeasurable[brownianFiltration hB (e i.castSucc)] (η' i))
    (hη2 : ∀ i, Integrable (fun ω => η i ω ^ 2) P)
    (hη2' : ∀ i, Integrable (fun ω => η' i ω ^ 2) P) (i k : Fin n) :
    Integrable (fun ω => (if s ≤ e i.castSucc ∧ e i.succ ≤ t then
        η i ω * (B (e i.succ) ω j - B (e i.castSucc) ω j) else 0) *
      (if s ≤ e k.castSucc ∧ e k.succ ≤ t then
        η' k ω * (B (e k.succ) ω j' - B (e k.castSucc) ω j') else 0)) P ∧
    ∀ A, MeasurableSet[brownianFiltration hB s] A →
      ∫ ω in A, (if s ≤ e i.castSucc ∧ e i.succ ≤ t then
        η i ω * (B (e i.succ) ω j - B (e i.castSucc) ω j) else 0) *
      (if s ≤ e k.castSucc ∧ e k.succ ≤ t then
        η' k ω * (B (e k.succ) ω j' - B (e k.castSucc) ω j') else 0) ∂P =
      if i = k then (if s ≤ e i.castSucc ∧ e i.succ ≤ t then
        (∫ ω in A, η i ω * η' i ω ∂P) * (if j = j' then ((e i.succ : ℝ) - e i.castSucc) else 0)
        else 0) else 0 := by
  have hle : ∀ i : Fin n, e i.castSucc ≤ e i.succ := fun i => (he i.castSucc_lt_succ).le
  by_cases hi : s ≤ e i.castSucc ∧ e i.succ ≤ t
  · by_cases hk : s ≤ e k.castSucc ∧ e k.succ ≤ t
    · simp only [if_pos hi, if_pos hk]
      rcases lt_trichotomy i k with hik | rfl | hik
      · have hb : e i.succ ≤ e k.castSucc := he.monotone (by
          rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.val_castSucc]
          exact Fin.lt_iff_val_lt_val.1 hik)
        obtain ⟨h1, h2⟩ := offdiag hB (hle i) hb (hle k) hi.1 j j' (hη i) (hη' k) (hη2 i)
          (hη2' k)
        exact ⟨h1, fun A hA => by rw [h2 A hA, if_neg hik.ne]⟩
      · obtain ⟨h1, h2⟩ := diag hB (hle i) hi.1 j j' (hη i) (hη' i) (hη2 i) (hη2' i)
        exact ⟨h1, fun A hA => by rw [h2 A hA, if_pos rfl]⟩
      · have hb : e k.succ ≤ e i.castSucc := he.monotone (by
          rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.val_castSucc]
          exact Fin.lt_iff_val_lt_val.1 hik)
        obtain ⟨h1, h2⟩ := offdiag hB (hle k) hb (hle i) hk.1 j' j (hη' k) (hη i) (hη2' k)
          (hη2 i)
        refine ⟨h1.congr (Eventually.of_forall fun ω => mul_comm _ _), fun A hA => ?_⟩
        rw [if_neg hik.ne']
        exact (integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)).trans (h2 A hA)
    · have hz : (fun ω => (if s ≤ e i.castSucc ∧ e i.succ ≤ t then
          η i ω * (B (e i.succ) ω j - B (e i.castSucc) ω j) else 0) *
          (if s ≤ e k.castSucc ∧ e k.succ ≤ t then
          η' k ω * (B (e k.succ) ω j' - B (e k.castSucc) ω j') else 0)) = fun _ => 0 :=
        funext fun ω => by simp only [if_neg hk, mul_zero]
      rw [hz]
      refine ⟨integrable_const 0, fun A hA => ?_⟩
      rw [integral_zero]
      split_ifs with h1 h2 <;> first | rfl | (subst h1; contradiction)
  · have hz : (fun ω => (if s ≤ e i.castSucc ∧ e i.succ ≤ t then
        η i ω * (B (e i.succ) ω j - B (e i.castSucc) ω j) else 0) *
        (if s ≤ e k.castSucc ∧ e k.succ ≤ t then
        η' k ω * (B (e k.succ) ω j' - B (e k.castSucc) ω j') else 0)) = fun _ => 0 :=
      funext fun ω => by simp only [if_neg hi, zero_mul]
    rw [hz]
    refine ⟨integrable_const 0, fun A hA => ?_⟩
    rw [integral_zero]
    split_ifs with h1 h2 <;> first | rfl | contradiction

lemma integral_at_zero {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (H : SimpleIntegrand 𝓕 P T)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : H.integral W 0 ω = 0 := by
  simp only [SimpleIntegrand.integral]
  refine sum_eq_zero fun i _ => ?_
  rw [min_eq_right (by positivity), min_eq_right (by positivity), sub_self, mul_zero]

lemma eta_sq {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (H : SimpleIntegrand 𝓕 P T) (s : ℝ≥0) :
    Integrable (fun ω => H.eval s ω ^ 2) P :=
  (memLp_two_iff_integrable_sq (eval_measurable H _).aestronglyMeasurable).1
    (eval_memLp H (xi_memLp2 H) _)

end BM
section StepMoment
variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma step_moment (hB : IsStdBrownian P B) {a b : ℝ≥0} (hab : a ≤ b) (j : Fin d) {k : ℕ}
    (hk : 1 ≤ k) {M ξ : Ω → ℝ} (hM : StronglyMeasurable[brownianFiltration hB a] M)
    (hξ : StronglyMeasurable[brownianFiltration hB a] ξ)
    (hM2 : Integrable (fun ω => |M ω| ^ (2 * k)) P)
    (hξ2 : Integrable (fun ω => |ξ ω| ^ (2 * k)) P) :
    Integrable (fun ω => |M ω + ξ ω * (B b ω j - B a ω j)| ^ (2 * k)) P ∧
    (∫ ω, |M ω + ξ ω * (B b ω j - B a ω j)| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) ≤
      (∫ ω, |M ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) +
        2 * k ^ 2 * ((b : ℝ) - a) * (∫ ω, |ξ ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) := by
  have hG1 := bc_measurable hB b j
  have hG2 := bc_measurable hB a j
  have hMm : Measurable M := (hM.mono ((brownianFiltration hB).le a)).measurable
  have hξm : Measurable ξ := (hξ.mono ((brownianFiltration hB).le a)).measurable
  have hv : (0 : ℝ) ≤ (b : ℝ) - a := sub_nonneg.2 (by exact_mod_cast hab)
  have hev := even_two_mul k
  have hξ2' : Integrable (fun ω => ξ ω ^ (2 * k)) P :=
    hξ2.congr (Eventually.of_forall fun ω => by simp only [hev.pow_abs])
  have hM2' : Integrable (fun ω => M ω ^ (2 * k)) P :=
    hM2.congr (Eventually.of_forall fun ω => by simp only [hev.pow_abs])
  have hξG : Integrable (fun ω => |ξ ω * (B b ω j - B a ω j)| ^ (2 * k)) P := by
    refine (indep_prod_integrable hB hab j (sm_pow hξ (2 * k)) hξ2' (2 * k)).1.congr
      (Eventually.of_forall fun ω => ?_)
    simp only [hev.pow_abs, mul_pow]
  have hint : Integrable (fun ω => |M ω + ξ ω * (B b ω j - B a ω j)| ^ (2 * k)) P := by
    have hmeas : Measurable (fun ω => |M ω + ξ ω * (B b ω j - B a ω j)| ^ (2 * k)) := by
      fun_prop
    refine ((hM2.add hξG).const_mul (2 ^ (2 * k))).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact abs_add_pow_le _ _ _
  have hYi : ∀ m ∈ range (2 * k + 1),
      Integrable (fun ω => ξ ω ^ m * M ω ^ (2 * k - m)) P := by
    intro m hm
    have hmle : m ≤ 2 * k := Nat.lt_succ_iff.1 (mem_range.1 hm)
    refine (hξ2.add hM2).mono' ((hξm.pow_const m).mul (hMm.pow_const _)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow]
    exact abs_pow_mul_le _ _ hmle
  have hterm : ∀ m ∈ range (2 * k + 1),
      Integrable (fun ω => (ξ ω * (B b ω j - B a ω j)) ^ m * M ω ^ (2 * k - m) *
        (Nat.choose (2 * k) m : ℝ)) P ∧
      ∫ ω, (ξ ω * (B b ω j - B a ω j)) ^ m * M ω ^ (2 * k - m) *
        (Nat.choose (2 * k) m : ℝ) ∂P =
        (∫ ω, ξ ω ^ m * M ω ^ (2 * k - m) ∂P) * (Nat.choose (2 * k) m : ℝ) *
          gmom ((b : ℝ) - a) m := by
    intro m hm
    obtain ⟨hi, he⟩ := indep_prod_integrable hB hab j
      (Y := fun ω => ξ ω ^ m * M ω ^ (2 * k - m)) (sm_mul (sm_pow hξ m) (sm_pow hM _))
      (hYi m hm) m
    have heq : (fun ω => (ξ ω * (B b ω j - B a ω j)) ^ m * M ω ^ (2 * k - m) *
        (Nat.choose (2 * k) m : ℝ)) = fun ω => (Nat.choose (2 * k) m : ℝ) *
          (ξ ω ^ m * M ω ^ (2 * k - m) * (B b ω j - B a ω j) ^ m) := by
      ext ω; rw [mul_pow]; ring
    rw [heq]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, he]; ring
  have hexp : ∫ ω, |M ω + ξ ω * (B b ω j - B a ω j)| ^ (2 * k) ∂P =
      ∫ ω, ∑ m ∈ range (2 * k + 1), ξ ω ^ m * M ω ^ (2 * k - m) *
        (Nat.choose (2 * k) m : ℝ) * gmom ((b : ℝ) - a) m ∂P := by
    have e1 : (fun ω => |M ω + ξ ω * (B b ω j - B a ω j)| ^ (2 * k)) = fun ω =>
        ∑ m ∈ range (2 * k + 1), (ξ ω * (B b ω j - B a ω j)) ^ m * M ω ^ (2 * k - m) *
          (Nat.choose (2 * k) m : ℝ) := by
      ext ω; rw [hev.pow_abs, add_comm, add_pow]
    rw [e1, integral_finset_sum _ (fun m hm => (hterm m hm).1),
      integral_finset_sum _ (fun m hm => ((hYi m hm).mul_const _).mul_const _)]
    refine sum_congr rfl fun m hm => ?_
    rw [(hterm m hm).2, integral_mul_const, integral_mul_const]
  set c : ℝ := 2 * k ^ 2 * ((b : ℝ) - a) with hc_def
  have hc : 0 ≤ c := by positivity
  have hMsq : Integrable (fun ω => (M ω ^ 2) ^ k) P :=
    hM2'.congr (Eventually.of_forall fun ω => by simp only [← pow_mul])
  have hξsq : Integrable (fun ω => (c * ξ ω ^ 2) ^ k) P :=
    (hξ2'.const_mul (c ^ k)).congr (Eventually.of_forall fun ω => by
      simp only [mul_pow, ← pow_mul])
  have hsum_int : Integrable (fun ω => (M ω ^ 2 + c * ξ ω ^ 2) ^ k) P := by
    have hmeas : Measurable (fun ω => (M ω ^ 2 + c * ξ ω ^ 2) ^ k) := by fun_prop
    refine ((hMsq.add hξsq).const_mul (2 ^ k)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have := abs_add_pow_le (M ω ^ 2) (c * ξ ω ^ 2) k
    rw [abs_pow]
    rwa [abs_of_nonneg (sq_nonneg (M ω)), abs_of_nonneg (mul_nonneg hc (sq_nonneg (ξ ω)))]
      at this
  have hbound : ∫ ω, ∑ m ∈ range (2 * k + 1), ξ ω ^ m * M ω ^ (2 * k - m) *
        (Nat.choose (2 * k) m : ℝ) * gmom ((b : ℝ) - a) m ∂P ≤
      ∫ ω, (M ω ^ 2 + c * ξ ω ^ 2) ^ k ∂P := by
    refine integral_mono (integrable_finset_sum _ fun m hm => ((hYi m hm).mul_const _).mul_const _)
      hsum_int (fun ω => ?_)
    exact poly_ineq k hv (M ω) (ξ ω)
  have hmink := real_minkowski (f := fun ω => M ω ^ 2) (g := fun ω => c * ξ ω ^ 2)
    (fun ω => sq_nonneg _) (fun ω => mul_nonneg hc (sq_nonneg _))
    (hMm.pow_const 2).aemeasurable ((hξm.pow_const 2).const_mul c).aemeasurable hk hMsq hξsq
  have hk0 : (0 : ℝ) ≤ 1 / k := by positivity
  have hMeq : ∫ ω, (M ω ^ 2) ^ k ∂P = ∫ ω, |M ω| ^ (2 * k) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω => by simp only [← pow_mul, hev.pow_abs])
  have hξeq : (∫ ω, (c * ξ ω ^ 2) ^ k ∂P) ^ (1 / (k : ℝ)) =
      c * (∫ ω, |ξ ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) := by
    have : ∫ ω, (c * ξ ω ^ 2) ^ k ∂P = c ^ k * ∫ ω, |ξ ω| ^ (2 * k) ∂P := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω => by
        simp only [mul_pow, ← pow_mul, hev.pow_abs])
    rw [this, Real.mul_rpow (pow_nonneg hc k) (integral_nonneg fun ω => by positivity), one_div,
      Real.pow_rpow_inv_natCast hc (by omega)]
  refine ⟨hint, ?_⟩
  calc (∫ ω, |M ω + ξ ω * (B b ω j - B a ω j)| ^ (2 * k) ∂P) ^ (1 / (k : ℝ))
      ≤ (∫ ω, (M ω ^ 2 + c * ξ ω ^ 2) ^ k ∂P) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (integral_nonneg fun ω => by positivity)
          (by rw [hexp]; exact hbound) hk0
    _ ≤ _ := hmink
    _ = _ := by rw [hMeq, hξeq]

end StepMoment
section Core
variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma inc_core (hB : IsStdBrownian P B) {T : ℝ≥0}
    (H : SimpleIntegrand (brownianFiltration hB) P T) (j : Fin d) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun ω => H.integral (fun s ω => B s ω j) t ω -
      H.integral (fun s ω => B s ω j) s ω) P ∧
    ∀ A, MeasurableSet[brownianFiltration hB s] A →
      ∫ ω in A, (H.integral (fun s ω => B s ω j) t ω -
        H.integral (fun s ω => B s ω j) s ω) ∂P = 0 := by
  obtain ⟨n, e, he, hrange⟩ := exists_refine (univ.image H.t ∪ {s, t}) ⟨s, by simp⟩
  have hH : ∀ k, H.t k ∈ Set.range e := fun k => by rw [hrange]; simp
  have hs : s ∈ Set.range e := by rw [hrange]; simp
  have ht : t ∈ Set.range e := by rw [hrange]; simp
  have hle : ∀ i : Fin n, e i.castSucc ≤ e i.succ := fun i => (he i.castSucc_lt_succ).le
  have hX : (fun ω => H.integral (fun s ω => B s ω j) t ω -
      H.integral (fun s ω => B s ω j) s ω) = fun ω => ∑ i : Fin n,
        if s ≤ e i.castSucc ∧ e i.succ ≤ t then
          H.eval (e i.succ) ω * (B (e i.succ) ω j - B (e i.castSucc) ω j) else 0 :=
    funext (incr_cells H he hH hs ht hst _)
  have hη1 : ∀ i : Fin n, Integrable (H.eval (e i.succ)) P := fun i =>
    (eval_memLp H (xi_memLp2 H) _).integrable one_le_two
  have hterm : ∀ i : Fin n, Integrable (fun ω =>
      if s ≤ e i.castSucc ∧ e i.succ ≤ t then
        H.eval (e i.succ) ω * (B (e i.succ) ω j - B (e i.castSucc) ω j) else 0) P := by
    intro i
    by_cases hc : s ≤ e i.castSucc ∧ e i.succ ≤ t
    · simp only [if_pos hc]
      simpa only [pow_one] using
        (indep_prod_integrable hB (hle i) j (eval_meas_cell H he hH i) (hη1 i) 1).1
    · simp only [if_neg hc]; exact integrable_const 0
  rw [hX]
  refine ⟨integrable_finset_sum _ fun i _ => hterm i, fun A hA => ?_⟩
  rw [integral_finset_sum _ fun i _ => (hterm i).integrableOn]
  refine sum_eq_zero fun i _ => ?_
  by_cases hc : s ≤ e i.castSucc ∧ e i.succ ≤ t
  · simp only [if_pos hc]
    exact sint_one hB (hle i) j (eval_meas_cell H he hH i) (hη1 i)
      ((brownianFiltration hB).mono hc.1 A hA)
  · simp only [if_neg hc, integral_zero]

lemma cov_core (hB : IsStdBrownian P B) {T : ℝ≥0}
    (H H' : SimpleIntegrand (brownianFiltration hB) P T) (j j' : Fin d) {s t : ℝ≥0}
    (hst : s ≤ t) :
    Integrable (fun ω => (H.integral (fun s ω => B s ω j) t ω -
        H.integral (fun s ω => B s ω j) s ω) *
      (H'.integral (fun s ω => B s ω j') t ω - H'.integral (fun s ω => B s ω j') s ω)) P ∧
    Integrable (fun ω => if j = j' then
        ∫ r in Set.Ioc (s : ℝ) t, H.eval r.toNNReal ω * H'.eval r.toNNReal ω else 0) P ∧
    ∀ A, MeasurableSet[brownianFiltration hB s] A →
      ∫ ω in A, (H.integral (fun s ω => B s ω j) t ω -
          H.integral (fun s ω => B s ω j) s ω) *
        (H'.integral (fun s ω => B s ω j') t ω - H'.integral (fun s ω => B s ω j') s ω) ∂P =
      ∫ ω in A, (if j = j' then
        ∫ r in Set.Ioc (s : ℝ) t, H.eval r.toNNReal ω * H'.eval r.toNNReal ω else 0) ∂P := by
  obtain ⟨n, e, he, hrange⟩ :=
    exists_refine (univ.image H.t ∪ univ.image H'.t ∪ {s, t}) ⟨s, by simp⟩
  have hH : ∀ k, H.t k ∈ Set.range e := fun k => by rw [hrange]; simp
  have hH' : ∀ k, H'.t k ∈ Set.range e := fun k => by rw [hrange]; simp
  have hs : s ∈ Set.range e := by rw [hrange]; simp
  have ht : t ∈ Set.range e := by rw [hrange]; simp
  have hprod : (fun ω => (H.integral (fun s ω => B s ω j) t ω -
        H.integral (fun s ω => B s ω j) s ω) *
      (H'.integral (fun s ω => B s ω j') t ω - H'.integral (fun s ω => B s ω j') s ω)) =
      fun ω => ∑ i : Fin n, ∑ k : Fin n,
        (if s ≤ e i.castSucc ∧ e i.succ ≤ t then
          H.eval (e i.succ) ω * (B (e i.succ) ω j - B (e i.castSucc) ω j) else 0) *
        (if s ≤ e k.castSucc ∧ e k.succ ≤ t then
          H'.eval (e k.succ) ω * (B (e k.succ) ω j' - B (e k.castSucc) ω j') else 0) := by
    funext ω
    rw [incr_cells H he hH hs ht hst, incr_cells H' he hH' hs ht hst, sum_mul_sum]
  have hpt := pair_term hB he (s := s) (t := t) j j' (fun i => H.eval (e i.succ))
    (fun i => H'.eval (e i.succ)) (fun i => eval_meas_cell H he hH i)
    (fun i => eval_meas_cell H' he hH' i) (fun i => eta_sq H _) (fun i => eta_sq H' _)
  beta_reduce at hpt
  have hR : (fun ω => if j = j' then
        ∫ r in Set.Ioc (s : ℝ) t, H.eval r.toNNReal ω * H'.eval r.toNNReal ω else 0) =
      fun ω => ∑ i : Fin n, if s ≤ e i.castSucc ∧ e i.succ ≤ t then
        (if j = j' then ((e i.succ : ℝ) - e i.castSucc) else 0) *
          (H.eval (e i.succ) ω * H'.eval (e i.succ) ω) else 0 := by
    funext ω
    rcases eq_or_ne j j' with rfl | hj
    · simp only [if_pos (rfl : j = j)]
      refine step_integral he hs ht hst (fun r => H.eval r ω * H'.eval r ω)
        (fun i => H.eval (e i.succ) ω * H'.eval (e i.succ) ω) ?_
      intro r _ _
      rw [eval_cells H he hH r ω, eval_cells H' he hH' r ω]
      exact sum_ite_unique_mul _ (fun i i' hi hi' => cells_disj he r i i' hi hi') _ _
    · simp only [if_neg hj, zero_mul, ite_self, sum_const_zero]
  have hRint : ∀ i : Fin n, Integrable (fun ω => if s ≤ e i.castSucc ∧ e i.succ ≤ t then
        (if j = j' then ((e i.succ : ℝ) - e i.castSucc) else 0) *
          (H.eval (e i.succ) ω * H'.eval (e i.succ) ω) else 0) P := by
    intro i
    by_cases hc : s ≤ e i.castSucc ∧ e i.succ ≤ t
    · simp only [if_pos hc]
      exact (int_mul_of_sq (eta_sq H _) (eta_sq H' _)
        ((eval_measurable H _).mul (eval_measurable H' _)).aestronglyMeasurable).const_mul _
    · simp only [if_neg hc]; exact integrable_const 0
  rw [hprod, hR]
  refine ⟨integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun k _ => (hpt i k).1,
    integrable_finset_sum _ fun i _ => hRint i, fun A hA => ?_⟩
  rw [integral_finset_sum _ fun i _ => (integrable_finset_sum _ fun k _ =>
    (hpt i k).1).integrableOn, integral_finset_sum _ fun i _ => (hRint i).integrableOn]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun k _ => (hpt i k).1.integrableOn]
  simp only [fun k => (hpt i k).2 A hA]
  rw [sum_ite_eq, if_pos (mem_univ _)]
  by_cases hc : s ≤ e i.castSucc ∧ e i.succ ≤ t
  · simp only [if_pos hc]
    rw [integral_const_mul, mul_comm]
  · simp only [if_neg hc, integral_zero]

lemma moment_induct (hB : IsStdBrownian P B) {n : ℕ} {e : Fin (n + 1) → ℝ≥0}
    (he : StrictMono e) (j : Fin d) {k : ℕ} (hk : 1 ≤ k) (ζ : Fin n → Ω → ℝ)
    (hζ : ∀ i, StronglyMeasurable[brownianFiltration hB (e i.castSucc)] (ζ i))
    (hζ2 : ∀ i, Integrable (fun ω => |ζ i ω| ^ (2 * k)) P) :
    ∀ m (hm : m ≤ n),
      StronglyMeasurable[brownianFiltration hB (e ⟨m, by omega⟩)]
        (fun ω => psumR (fun i => ζ i ω * (B (e i.succ) ω j - B (e i.castSucc) ω j)) m) ∧
      Integrable (fun ω => |psumR (fun i => ζ i ω *
        (B (e i.succ) ω j - B (e i.castSucc) ω j)) m| ^ (2 * k)) P ∧
      (∫ ω, |psumR (fun i => ζ i ω * (B (e i.succ) ω j - B (e i.castSucc) ω j)) m| ^ (2 * k)
        ∂P) ^ (1 / (k : ℝ)) ≤
        psumR (fun i => 2 * k ^ 2 * ((e i.succ : ℝ) - e i.castSucc) *
          (∫ ω, |ζ i ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ))) m := by
  have h2k : 2 * k ≠ 0 := by omega
  have h1k : (1 : ℝ) / k ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.2 (by omega))
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [psumR_zero, abs_zero, zero_pow h2k, integral_zero, Real.zero_rpow h1k, le_refl,
      and_true]
    exact ⟨stronglyMeasurable_const, integrable_const 0⟩
  | succ m ih =>
    intro hm
    have hmn : m < n := by omega
    obtain ⟨h1, h2, h3⟩ := ih hmn.le
    have h1' : StronglyMeasurable[brownianFiltration hB (e (⟨m, hmn⟩ : Fin n).castSucc)]
        (fun ω => psumR (fun i => ζ i ω * (B (e i.succ) ω j - B (e i.castSucc) ω j)) m) := h1
    have hle : e (⟨m, hmn⟩ : Fin n).castSucc ≤ e (⟨m, hmn⟩ : Fin n).succ :=
      (he Fin.castSucc_lt_succ).le
    obtain ⟨hi, hN⟩ := step_moment hB hle j hk h1' (hζ ⟨m, hmn⟩) h2 (hζ2 ⟨m, hmn⟩)
    simp only [psumR_succ _ hmn]
    refine ⟨?_, hi, hN.trans (by linarith)⟩
    have : StronglyMeasurable[brownianFiltration hB (e (⟨m, hmn⟩ : Fin n).succ)] (fun ω =>
        psumR (fun i => ζ i ω * (B (e i.succ) ω j - B (e i.castSucc) ω j)) m +
          ζ ⟨m, hmn⟩ ω * (B (e (⟨m, hmn⟩ : Fin n).succ) ω j -
            B (e (⟨m, hmn⟩ : Fin n).castSucc) ω j)) :=
      sm_add (h1'.mono ((brownianFiltration hB).mono hle))
        (sm_mul ((hζ ⟨m, hmn⟩).mono ((brownianFiltration hB).mono hle))
          (sm_sub (bc_sm hB le_rfl j) (bc_sm hB hle j)))
    exact this

end Core

end Step

theorem simple_add {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (H H' : SimpleIntegrand 𝓕 P T) (c : ℝ) :
    ∃ G : SimpleIntegrand 𝓕 P T, (∀ s ω, G.eval s ω = H.eval s ω + c * H'.eval s ω) ∧
      (∀ (W : ℝ≥0 → Ω → ℝ) t ω, G.integral W t ω = H.integral W t ω + c * H'.integral W t ω) ∧
      ∀ q : ℝ≥0∞, (∀ i, MemLp (H.ξ i) q P) → (∀ i, MemLp (H'.ξ i) q P) →
        ∀ i, MemLp (G.ξ i) q P := by
  classical
  obtain ⟨n, e, he, hrange⟩ :=
    Step.exists_refine (Finset.univ.image H.t ∪ Finset.univ.image H'.t) ⟨H.t 0, by simp⟩
  have hH : ∀ k, H.t k ∈ Set.range e := fun k => by rw [hrange]; simp
  have hH' : ∀ k, H'.t k ∈ Set.range e := fun k => by rw [hrange]; simp
  have hstart : e 0 = 0 := by
    obtain ⟨p, hp⟩ := hH 0
    rw [H.start] at hp
    exact le_antisymm (hp ▸ he.monotone (Fin.zero_le p)) (by positivity)
  have hfinish : e (Fin.last n) = T := by
    obtain ⟨p, hp⟩ := hH (Fin.last H.r)
    rw [H.finish] at hp
    refine le_antisymm ?_ (hp ▸ he.monotone (Fin.le_last p))
    have hm : e (Fin.last n) ∈ Set.range e := ⟨_, rfl⟩
    rw [hrange] at hm
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hm
    rcases hm with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← hk]; exact (H.mono (Fin.le_last k)).trans_eq H.finish
    · rw [← hk]; exact (H'.mono (Fin.le_last k)).trans_eq H'.finish
  have hmem2 : ∀ i : Fin n, MemLp (fun ω => H.eval (e i.succ) ω + c * H'.eval (e i.succ) ω) 2 P :=
    fun i => (Step.eval_memLp H (Step.xi_memLp2 H) _).add
      ((Step.eval_memLp H' (Step.xi_memLp2 H') _).const_mul c)
  let G : SimpleIntegrand 𝓕 P T :=
    { r := n
      t := e
      mono := he.monotone
      start := hstart
      finish := hfinish
      ξ := fun i ω => H.eval (e i.succ) ω + c * H'.eval (e i.succ) ω
      meas := fun i => Step.sm_add (Step.eval_meas_cell H he hH i)
        ((Step.eval_meas_cell H' he hH' i).const_mul c)
      sq := fun i => Step.lintegral_sq_of_memLp (hmem2 i) }
  refine ⟨G, fun s ω => ?_, fun W u ω => ?_, fun q hq hq' i => ?_⟩
  · rw [Step.eval_cells H he hH s ω, Step.eval_cells H' he hH' s ω, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    show ∑ i : Fin n, (if e i.castSucc < s ∧ s ≤ e i.succ then
      H.eval (e i.succ) ω + c * H'.eval (e i.succ) ω else 0) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  · show ∑ i : Fin n, (H.eval (e i.succ) ω + c * H'.eval (e i.succ) ω) *
      ((fun x => W (min x u) ω) (e i.succ) - (fun x => W (min x u) ω) (e i.castSucc)) = _
    simp only [SimpleIntegrand.integral]
    rw [Step.refine_sum H he hH (fun x => W (min x u) ω) ω,
      Step.refine_sum H' he hH' (fun x => W (min x u) ω) ω, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · exact (Step.eval_memLp H hq _).add ((Step.eval_memLp H' hq' _).const_mul c)

theorem simple_eval_progressive {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (H : SimpleIntegrand 𝓕 P T) : IsStronglyProgressive 𝓕 H.eval := by
  intro i
  show StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 i)]
    (fun p : Set.Iic i × Ω => ∑ k : Fin H.r,
      if H.t k.castSucc < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ H.t k.succ then H.ξ k p.2 else 0)
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_
  by_cases hk : H.t k.castSucc < i
  · have hξ : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 i)]
        (fun p : Set.Iic i × Ω => H.ξ k p.2) :=
      ((H.meas k).mono (𝓕.mono hk.le)).comp_measurable measurable_snd
    have hset0 : MeasurableSet {x : Set.Iic i | H.t k.castSucc < (x : ℝ≥0) ∧
        (x : ℝ≥0) ≤ H.t k.succ} :=
      measurableSet_Ioc.preimage measurable_subtype_coe
    have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
        {p : Set.Iic i × Ω | H.t k.castSucc < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ H.t k.succ} :=
      hset0.preimage measurable_fst
    have := hξ.indicator hset
    convert this using 1
    ext p
    by_cases h : H.t k.castSucc < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ H.t k.succ <;>
      simp [h, Set.indicator_apply]
  · have h0 : ∀ p : Set.Iic i × Ω,
        ¬ (H.t k.castSucc < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ H.t k.succ) :=
      fun p h => hk (h.1.trans_le (Set.mem_Iic.1 p.1.2))
    simp only [h0, if_false]
    exact stronglyMeasurable_const

variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem simple_integral_adapted (hB : IsStdBrownian P B) {T : ℝ≥0}
    (H : SimpleIntegrand (brownianFiltration hB) P T) (j : Fin d) (t : ℝ≥0) :
    StronglyMeasurable[brownianFiltration hB t] (H.integral (fun s ω => B s ω j) t) := by
  show StronglyMeasurable[brownianFiltration hB t] (fun ω => ∑ i : Fin H.r,
    H.ξ i ω * (B (min (H.t i.succ) t) ω j - B (min (H.t i.castSucc) t) ω j))
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  by_cases h : H.t i.castSucc ≤ t
  · exact Step.sm_mul ((H.meas i).mono ((brownianFiltration hB).mono h))
      (Step.sm_sub (Step.bc_sm hB (min_le_right _ _) j) (Step.bc_sm hB (min_le_right _ _) j))
  · have h1 : t ≤ H.t i.castSucc := le_of_lt (lt_of_not_ge h)
    have h' : t ≤ H.t i.succ := h1.trans (H.mono Fin.castSucc_lt_succ.le)
    simp only [min_eq_right h', min_eq_right h1, sub_self, mul_zero]
    exact stronglyMeasurable_const

theorem simple_integral_memLp (hB : IsStdBrownian P B) {T : ℝ≥0}
    (H : SimpleIntegrand (brownianFiltration hB) P T) (j : Fin d) (t : ℝ≥0) :
    MemLp (H.integral (fun s ω => B s ω j) t) 2 P := by
  show MemLp (fun ω => ∑ i : Fin H.r,
    H.ξ i ω * (B (min (H.t i.succ) t) ω j - B (min (H.t i.castSucc) t) ω j)) 2 P
  refine memLp_finsetSum _ fun i _ => ?_
  by_cases h : H.t i.castSucc ≤ t
  · rw [min_eq_left h]
    have hab : H.t i.castSucc ≤ min (H.t i.succ) t :=
      le_min (H.mono Fin.castSucc_lt_succ.le) h
    have hξ2 : Integrable (fun ω => H.ξ i ω ^ 2) P :=
      (memLp_two_iff_integrable_sq (Step.xi_measurable H i).aestronglyMeasurable).1
        (Step.xi_memLp2 H i)
    have := (Step.indep_prod_integrable hB hab j (Step.sm_pow (H.meas i) 2) hξ2 2).1
    have hm : Measurable (fun ω => H.ξ i ω *
        (B (min (H.t i.succ) t) ω j - B (H.t i.castSucc) ω j)) :=
      (Step.xi_measurable H i).mul ((Step.bc_measurable hB _ j).sub (Step.bc_measurable hB _ j))
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [mul_pow]
  · have h1 : t ≤ H.t i.castSucc := le_of_lt (lt_of_not_ge h)
    have h' : t ≤ H.t i.succ := h1.trans (H.mono Fin.castSucc_lt_succ.le)
    simp only [min_eq_right h', min_eq_right h1, sub_self, mul_zero]
    exact MemLp.zero

theorem simple_isometry (hB : IsStdBrownian P B) {T : ℝ≥0}
    (H H' : SimpleIntegrand (brownianFiltration hB) P T) (j j' : Fin d) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, H.integral (fun s ω => B s ω j) t ω * H'.integral (fun s ω => B s ω j') t ω ∂P =
      if j = j' then
        ∫ ω, ∫ s in Set.Icc (0 : ℝ) t, H.eval s.toNNReal ω * H'.eval s.toNNReal ω ∂volume ∂P
      else 0 := by
  obtain ⟨-, -, h3⟩ := Step.cov_core hB H H' j j' (by positivity : (0 : ℝ≥0) ≤ t)
  have := h3 Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ, Step.integral_at_zero, sub_zero, NNReal.coe_zero] at this
  rw [this]
  split_ifs with h
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [integral_Icc_eq_integral_Ioc]
  · simp

theorem simple_condExp_increment (hB : IsStdBrownian P B) {T : ℝ≥0}
    (H : SimpleIntegrand (brownianFiltration hB) P T) (j : Fin d) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : t ≤ T) :
    P[fun ω => H.integral (fun s ω => B s ω j) t ω - H.integral (fun s ω => B s ω j) s ω
      | brownianFiltration hB s] =ᵐ[P] 0 := by
  obtain ⟨hint, hset⟩ := Step.inc_core hB H j hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((brownianFiltration hB).le s) hint
    (g := 0) (fun _ _ _ => integrableOn_zero) (fun A hA _ => ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rw [hset A hA]; simp

theorem simple_condExp_cov (hB : IsStdBrownian P B) {T : ℝ≥0}
    (H H' : SimpleIntegrand (brownianFiltration hB) P T) (j j' : Fin d) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : t ≤ T) :
    P[fun ω => (H.integral (fun s ω => B s ω j) t ω - H.integral (fun s ω => B s ω j) s ω) *
        (H'.integral (fun s ω => B s ω j') t ω - H'.integral (fun s ω => B s ω j') s ω)
      | brownianFiltration hB s] =ᵐ[P]
    P[fun ω => if j = j' then
        ∫ r in Set.Ioc (s : ℝ) t, H.eval r.toNNReal ω * H'.eval r.toNNReal ω else 0
      | brownianFiltration hB s] := by
  obtain ⟨h1, h2, h3⟩ := Step.cov_core hB H H' j j' hst
  have hm := (brownianFiltration hB).le s
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm h1
    (fun _ _ _ => integrable_condExp.integrableOn) (fun A hA _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_condExp hm h2 hA, h3 A hA]

theorem simple_moment (hB : IsStdBrownian P B) {T : ℝ≥0}
    (H : SimpleIntegrand (brownianFiltration hB) P T) (j : Fin d) (k : ℕ) (hk : 1 ≤ k)
    (hξ : ∀ i, MemLp (H.ξ i) ((2 * k : ℕ) : ℝ≥0∞) P) {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, |H.integral (fun s ω => B s ω j) t ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) ≤
      momC k * ∫ s in Set.Icc (0 : ℝ) t,
        (∫ ω, |H.eval s.toNNReal ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) := by
  classical
  have h2k : 2 * k ≠ 0 := by omega
  have h1k : (1 : ℝ) / k ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.2 (by omega))
  obtain ⟨n, e, he, hrange⟩ := Step.exists_refine (Finset.univ.image H.t ∪ {t}) ⟨t, by simp⟩
  have hH : ∀ k, H.t k ∈ Set.range e := fun k => by rw [hrange]; simp
  have ht' : t ∈ Set.range e := by rw [hrange]; simp
  have h0 : (0 : ℝ≥0) ∈ Set.range e := H.start ▸ hH 0
  have h0t : (0 : ℝ≥0) ≤ t := by positivity

  set N : (Ω → ℝ) → ℝ := fun f => (∫ ω, |f ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) with hN
  have hN0 : N (fun _ => 0) = 0 := by
    simp only [hN, abs_zero, zero_pow h2k, integral_zero, Real.zero_rpow h1k]
  have hNnn : ∀ f, 0 ≤ N f := fun f =>
    Real.rpow_nonneg (integral_nonneg fun ω => by positivity) _
  have hηk : ∀ i : Fin n, Integrable (fun ω => |H.eval (e i.succ) ω| ^ (2 * k)) P := fun i => by
    simpa only [Real.norm_eq_abs] using
      (Step.eval_memLp H hξ (e i.succ)).integrable_norm_pow h2k
  let ζ : Fin n → Ω → ℝ := fun i ω =>
    if 0 ≤ e i.castSucc ∧ e i.succ ≤ t then H.eval (e i.succ) ω else 0
  have hζ : ∀ i, StronglyMeasurable[brownianFiltration hB (e i.castSucc)] (ζ i) := by
    intro i
    by_cases hc : 0 ≤ e i.castSucc ∧ e i.succ ≤ t
    · simp only [ζ, if_pos hc]; exact Step.eval_meas_cell H he hH i
    · simp only [ζ, if_neg hc]; exact stronglyMeasurable_const
  have hζ2 : ∀ i, Integrable (fun ω => |ζ i ω| ^ (2 * k)) P := by
    intro i
    by_cases hc : 0 ≤ e i.castSucc ∧ e i.succ ≤ t
    · simp only [ζ, if_pos hc]; exact hηk i
    · simp only [ζ, if_neg hc, abs_zero, zero_pow h2k]; exact integrable_const 0
  have hNζ : ∀ i, N (ζ i) = if 0 ≤ e i.castSucc ∧ e i.succ ≤ t then
      N (H.eval (e i.succ)) else 0 := by
    intro i
    by_cases hc : 0 ≤ e i.castSucc ∧ e i.succ ≤ t
    · simp only [ζ, if_pos hc]
    · simp only [ζ, if_neg hc]; exact hN0

  have hI : ∀ ω, H.integral (fun s ω => B s ω j) t ω =
      Step.psumR (fun i => ζ i ω * (B (e i.succ) ω j - B (e i.castSucc) ω j)) n := by
    intro ω
    have := Step.incr_cells H he hH h0 ht' h0t (fun s ω => B s ω j) ω
    rw [Step.integral_at_zero, sub_zero] at this
    rw [this, Step.psumR_full]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hc : 0 ≤ e i.castSucc ∧ e i.succ ≤ t
    · simp only [ζ, if_pos hc]
    · simp only [ζ, if_neg hc, zero_mul]
  obtain ⟨-, -, hmom⟩ := Step.moment_induct hB he j hk ζ hζ hζ2 n le_rfl
  have hLHS : (∫ ω, |H.integral (fun s ω => B s ω j) t ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) ≤
      ∑ i : Fin n, 2 * k ^ 2 * ((e i.succ : ℝ) - e i.castSucc) * N (ζ i) := by
    simp only [hI]
    rw [← Step.psumR_full]
    exact hmom

  have hRHS : ∫ s in Set.Icc (0 : ℝ) t, N (H.eval s.toNNReal) =
      ∑ i : Fin n, if 0 ≤ e i.castSucc ∧ e i.succ ≤ t then
        ((e i.succ : ℝ) - e i.castSucc) * N (H.eval (e i.succ)) else 0 := by
    rw [integral_Icc_eq_integral_Ioc]
    have := Step.step_integral he h0 ht' h0t (fun r => N (H.eval r))
      (fun i => N (H.eval (e i.succ))) ?_
    · simpa only [NNReal.coe_zero] using this
    · intro r _ _
      have hfun : H.eval r = fun ω => ∑ i : Fin n,
          if e i.castSucc < r ∧ r ≤ e i.succ then H.eval (e i.succ) ω else 0 :=
        funext (Step.eval_cells H he hH r)
      show N (H.eval r) = _
      rw [hfun]
      exact Step.sum_ite_unique_fun _ (fun i i' hi hi' => Step.cells_disj he r i i' hi hi')
        (fun i => H.eval (e i.succ)) N hN0
  show N (H.integral (fun s ω => B s ω j) t) ≤ momC k * ∫ s in Set.Icc (0 : ℝ) t, N (H.eval s.toNNReal)
  refine hLHS.trans ?_
  rw [hRHS, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hNζ i]
  have hv : (0 : ℝ) ≤ (e i.succ : ℝ) - e i.castSucc :=
    sub_nonneg.2 (by exact_mod_cast (he Fin.castSucc_lt_succ).le)
  by_cases hc : 0 ≤ e i.castSucc ∧ e i.succ ≤ t
  · simp only [if_pos hc]
    have := hNnn (H.eval (e i.succ))
    have hm : 2 * (k : ℝ) ^ 2 ≤ momC k := by unfold momC; linarith
    calc 2 * (k : ℝ) ^ 2 * ((e i.succ : ℝ) - e i.castSucc) * N (H.eval (e i.succ))
        = (2 * (k : ℝ) ^ 2) * (((e i.succ : ℝ) - e i.castSucc) * N (H.eval (e i.succ))) := by
          ring
      _ ≤ momC k * (((e i.succ : ℝ) - e i.castSucc) * N (H.eval (e i.succ))) :=
          mul_le_mul_of_nonneg_right hm (mul_nonneg hv this)
  · simp only [if_neg hc, mul_zero, le_refl]

theorem simple_progressive_version (hB : IsStdBrownian P B) {T : ℝ≥0}
    (H : SimpleIntegrand (brownianFiltration hB) P T) (j : Fin d) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsStronglyProgressive (brownianFiltration hB) I ∧
      ∀ t, I t =ᵐ[P] H.integral (fun s ω => B s ω j) t := by
  obtain ⟨B', hB'p, hB'e⟩ := bm_progressive_version hB
  refine ⟨fun t ω => ∑ k : Fin H.r,
    H.ξ k ω * (B' (min (H.t k.succ) t) ω j - B' (min (H.t k.castSucc) t) ω j), ?_, ?_⟩
  · intro i
    show StronglyMeasurable[Subtype.instMeasurableSpace.prod (brownianFiltration hB i)]
      (fun p : Set.Iic i × Ω => ∑ k : Fin H.r, H.ξ k p.2 *
        (B' (min (H.t k.succ) (p.1 : ℝ≥0)) p.2 j - B' (min (H.t k.castSucc) (p.1 : ℝ≥0)) p.2 j))
    refine Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_
    by_cases hk : H.t k.castSucc < i
    · have hξ : StronglyMeasurable[Subtype.instMeasurableSpace.prod (brownianFiltration hB i)]
          (fun p : Set.Iic i × Ω => H.ξ k p.2) :=
        ((H.meas k).mono ((brownianFiltration hB).mono hk.le)).comp_measurable measurable_snd
      have hmin : ∀ x : ℝ≥0, Measurable[Subtype.instMeasurableSpace.prod (brownianFiltration hB i),
          Subtype.instMeasurableSpace.prod (brownianFiltration hB i)]
          (fun p : Set.Iic i × Ω => ((⟨min x (p.1 : ℝ≥0), Set.mem_Iic.2 ((min_le_right _ _).trans (Set.mem_Iic.1 p.1.2))⟩ :
            Set.Iic i), p.2)) := by
        intro x
        refine Measurable.prodMk ?_ measurable_snd
        refine Measurable.subtype_mk ?_
        exact (measurable_const.min measurable_subtype_coe).comp measurable_fst
      have hc : ∀ x : ℝ≥0, StronglyMeasurable[Subtype.instMeasurableSpace.prod
          (brownianFiltration hB i)] (fun p : Set.Iic i × Ω => B' (min x (p.1 : ℝ≥0)) p.2 j) :=
        fun x => (continuous_apply j).comp_stronglyMeasurable ((hB'p i).comp_measurable (hmin x))
      exact Step.sm_mul hξ (Step.sm_sub (hc _) (hc _))
    · have h1 : ∀ p : Set.Iic i × Ω, min (H.t k.castSucc) (p.1 : ℝ≥0) = p.1 := fun p =>
        min_eq_right ((Set.mem_Iic.1 p.1.2).trans (le_of_not_gt hk))
      have h2 : ∀ p : Set.Iic i × Ω, min (H.t k.succ) (p.1 : ℝ≥0) = p.1 := fun p =>
        min_eq_right (((Set.mem_Iic.1 p.1.2).trans (le_of_not_gt hk)).trans (H.mono Fin.castSucc_lt_succ.le))
      simp only [h1, h2, sub_self, mul_zero]
      exact stronglyMeasurable_const
  · intro t
    have hall : ∀ᵐ ω ∂P, ∀ m : Fin (H.r + 1), B' (min (H.t m) t) ω = B (min (H.t m) t) ω :=
      ae_all_iff.2 fun m => hB'e _
    filter_upwards [hall] with ω hω
    simp only [SimpleIntegrand.integral]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hω k.succ, hω k.castSucc]

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B) {T : ℝ≥0}
  (H H' : Peng1990.SMP.SimpleIntegrand (Peng1990.SMP.brownianFiltration hB) P T) (j j' : Fin d) {s t : ℝ≥0}
  (hst : s ≤ t) (ht : t ≤ T) :
    P[fun ω => (H.integral (fun s ω => B s ω j) t ω - H.integral (fun s ω => B s ω j) s ω) *
        (H'.integral (fun s ω => B s ω j') t ω - H'.integral (fun s ω => B s ω j') s ω)
      | brownianFiltration hB s] =ᵐ[P]
    P[fun ω => if j = j' then
        ∫ r in Set.Ioc (s : ℝ) t, H.eval r.toNNReal ω * H'.eval r.toNNReal ω else 0
      | brownianFiltration hB s] := by
  apply Peng1990.SMP.simple_condExp_cov <;> assumption

