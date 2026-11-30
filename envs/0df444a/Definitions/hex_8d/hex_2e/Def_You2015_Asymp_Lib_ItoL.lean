-- Prove2me | Definitions.hex_8d.hex_2e.Def_You2015_Asymp_Lib_ItoL
-- name    : You2015_Asymp_Lib_ItoL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:39:33.908583+00:00
-- url     : https://prove2.me/theorems/8d2e66a5-8930-5a6e-937c-4606641987d5
-- title:
--   Support library for You et al. (2015): vector Itô integrals
-- statement:
--   Properties of the vector-valued Itô integral $I(t)=\int_0^t H(s)\,dB(s)$ of a progressively measurable square-integrable integrand $H$ against an $m$-dimensional $(\mathcal F_t)$-Brownian motion $B$, as used in the stability analysis of You, Liu, Lu, Mao and Qiu (2015):
--
--   1. $I(t)$ is square integrable and $I(0)=0$ almost surely;
--   2. increments have zero conditional mean, $\mathbb E[I(t)-I(s)\mid\mathcal F_s]=0$;
--   3. the conditional covariance of increments of two integrals is
--   $$\mathbb E\big[(I^H_i(t)-I^H_i(s))(I^{H\prime}_l(t)-I^{H\prime}_l(s))\mid\mathcal F_s\big]=\mathbb E\Big[\int_s^t H_i(v)H^\prime_l(v)\,dv\;\Big|\;\mathcal F_s\Big]$$
--   when both integrals are driven by the same Brownian coordinate, and $0$ otherwise;
--   4. the Itô isometry $\mathbb E\|I(t)-I(s)\|^2=\mathbb E\int_s^t\|H(v)\|^2\,dv$.
--
--   These facts underlie the martingale estimates for the continuous part of the hybrid SDE solution.
--
--   **Formalization Note** Each coordinate is reduced to a scalar Itô integral built from simple integrands; the scalar theory is in the sub-namespace `You2015.Asymp.Lib.ItoLP`.
-- source:
--   S. You, Stabilization of Hybrid Systems by Feedback Control Based on Discrete-Time State Observations, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4 (You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015), Section 3 (Theorems 3.1-3.2, Lemma 3.4, (3.15))

import Definitions.hex_3b.hex_bb.Def_You2015_Asymp_Lib_Base
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace You2015.Asymp.Lib
namespace ItoLP
open Asymptotics
open scoped Matrix
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
open You2015.Shared (IsFBrownian)
def L2F {E : Type*} [NormedAddCommGroup E] (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (φ : ℝ≥0 → Ω → E) : Prop :=
  IsStronglyProgressive 𝓕 φ ∧
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖φ s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P < ⊤
structure PSI (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) where
  r : ℕ
  t : Fin (r + 1) → ℝ≥0
  mono : Monotone t
  start : t 0 = 0
  finish : t (Fin.last r) = T
  ξ : Fin r → Ω → ℝ
  meas : ∀ i, StronglyMeasurable[𝓕 (t i.castSucc)] (ξ i)
  sq : ∀ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ 2 ∂P < ⊤
namespace PSI
variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
noncomputable def eval (H : PSI 𝓕 P T) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin H.r, if H.t i.castSucc < s ∧ s ≤ H.t i.succ then H.ξ i ω else 0
noncomputable def integral (H : PSI 𝓕 P T) (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0)
    (ω : Ω) : ℝ :=
  ∑ i : Fin H.r, H.ξ i ω * (W (min (H.t i.succ) u) ω - W (min (H.t i.castSucc) u) ω)
end PSI
def PIto (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) (H : ℝ≥0 → Ω → ℝ) (J : ℝ≥0 → Ω → ℝ) : Prop :=
  L2F 𝓕 P T H ∧ StronglyAdapted 𝓕 J ∧
    ∃ Hs : ℕ → PSI 𝓕 P T,
      Tendsto (fun m => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
          ‖(Hs m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) atTop (𝓝 0) ∧
      ∀ t ≤ T, Tendsto (fun m => ∫⁻ ω, ‖(Hs m).integral W t ω - J t ω‖ₑ ^ 2 ∂P)
          atTop (𝓝 0)
section BMf
variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ}
theorem bmeas (hB : IsFBrownian P 𝓕 B) (t : ℝ≥0) : Measurable (B t) :=
  (hB.adapted t).mono (𝓕.le t) le_rfl
theorem bm_measurable_filtration (hB : IsFBrownian P 𝓕 B) {s t : ℝ≥0} (hst : s ≤ t) :
    StronglyMeasurable[𝓕 t] (B s) :=
  ((hB.adapted s).mono (𝓕.mono hst) le_rfl).stronglyMeasurable
theorem bm_indep_increment (hB : IsFBrownian P 𝓕 B) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (𝓕 s) (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) P := by
  have h := hB.indep_incr s (t - s)
  rw [add_tsub_cancel_of_le hst] at h
  exact h.symm
theorem bm_increment_iIndep (hB : IsFBrownian P 𝓕 B) {s t : ℝ≥0} (hst : s ≤ t) :
    iIndepFun (fun (j : Fin d) (ω : Ω) => B t ω j - B s ω j) P := by
  have := hB.indep_coord.comp (fun _ (x : ℝ≥0 → ℝ) => x t - x s)
    (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s))
  exact this
theorem bm_increment_law (hB : IsFBrownian P 𝓕 B) {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) :
    HasLaw (fun ω => B t ω j - B s ω j) (gaussianReal 0 (t - s)) P := by
  have h := (hB.brownian j).toIsPreBrownianReal.hasLaw_sub t s
  convert h using 2
  · rfl
  apply NNReal.eq
  have : (s : ℝ) ≤ t := by exact_mod_cast hst
  simp only [coe_nndist, Real.dist_eq, NNReal.coe_sub hst, NNReal.val_eq_coe]
  rw [abs_of_nonneg (sub_nonneg.mpr this)]
end BMf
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
lemma refine_sum (H : PSI 𝓕 P T) {n : ℕ} {e : Fin (n + 1) → ℝ≥0}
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
  simp only [PSI.eval, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
lemma eval_cells (H : PSI 𝓕 P T) {n : ℕ} {e : Fin (n + 1) → ℝ≥0}
    (he : StrictMono e) (hH : ∀ k, H.t k ∈ Set.range e) (s : ℝ≥0) (ω : Ω) :
    H.eval s ω = ∑ i : Fin n, if e i.castSucc < s ∧ s ≤ e i.succ then
      H.eval (e i.succ) ω else 0 := by
  set g : ℝ≥0 → ℝ := fun x => if s ≤ x then 1 else 0 with hg
  have h1 : H.eval s ω = ∑ k, H.ξ k ω * (g (H.t k.succ) - g (H.t k.castSucc)) := by
    simp only [PSI.eval]
    refine sum_congr rfl fun k _ => ?_
    exact ind_cell (H.mono (k.castSucc_lt_succ).le) _
  rw [h1, refine_sum H he hH g ω]
  refine sum_congr rfl fun i _ => ?_
  exact (ind_cell (he (i.castSucc_lt_succ)).le _).symm
lemma eval_meas_cell (H : PSI 𝓕 P T) {n : ℕ} {e : Fin (n + 1) → ℝ≥0}
    (he : StrictMono e) (hH : ∀ k, H.t k ∈ Set.range e) (i : Fin n) :
    StronglyMeasurable[𝓕 (e i.castSucc)] (H.eval (e i.succ)) := by
  show StronglyMeasurable[𝓕 (e i.castSucc)] (fun ω => ∑ k : Fin H.r,
    if H.t k.castSucc < e i.succ ∧ e i.succ ≤ H.t k.succ then H.ξ k ω else 0)
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_
  by_cases h : H.t k.castSucc < e i.succ ∧ e i.succ ≤ H.t k.succ
  · simp only [if_pos h]
    exact (H.meas k).mono (𝓕.mono (le_cs_of_lt_succ he (hH _) i h.1))
  · simp only [if_neg h]; exact stronglyMeasurable_const
lemma eval_measurable (H : PSI 𝓕 P T) (s : ℝ≥0) : Measurable (H.eval s) := by
  show Measurable (fun ω => ∑ k : Fin H.r,
    if H.t k.castSucc < s ∧ s ≤ H.t k.succ then H.ξ k ω else 0)
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  by_cases h : H.t k.castSucc < s ∧ s ≤ H.t k.succ
  · simp only [if_pos h]
    exact ((H.meas k).mono (𝓕.le _)).measurable
  · simp only [if_neg h]; exact measurable_const
lemma xi_measurable (H : PSI 𝓕 P T) (k : Fin H.r) : Measurable (H.ξ k) :=
  ((H.meas k).mono (𝓕.le _)).measurable
lemma eval_memLp (H : PSI 𝓕 P T) {q : ℝ≥0∞} (hq : ∀ k, MemLp (H.ξ k) q P)
    (s : ℝ≥0) : MemLp (H.eval s) q P := by
  show MemLp (fun ω => ∑ k : Fin H.r,
    if H.t k.castSucc < s ∧ s ≤ H.t k.succ then H.ξ k ω else 0) q P
  refine memLp_finsetSum (f := fun k ω =>
    if H.t k.castSucc < s ∧ s ≤ H.t k.succ then H.ξ k ω else 0) _ fun k _ => ?_
  by_cases h : H.t k.castSucc < s ∧ s ≤ H.t k.succ
  · simp only [if_pos h]; exact hq k
  · simp only [if_neg h]; exact MemLp.zero
lemma xi_memLp2 (H : PSI 𝓕 P T) (k : Fin H.r) : MemLp (H.ξ k) 2 P := by
  rw [memLp_two_iff_integrable_sq (xi_measurable H k).aestronglyMeasurable]
  refine ⟨((xi_measurable H k).pow_const 2).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, enorm_pow] using H.sq k
lemma lintegral_sq_of_memLp {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P < ⊤ := by
  have := ((memLp_two_iff_integrable_sq hf.1).1 hf).2
  simpa [HasFiniteIntegral, enorm_pow] using this
lemma incr_cells (H : PSI 𝓕 P T) {n : ℕ} {e : Fin (n + 1) → ℝ≥0}
    (he : StrictMono e) (hH : ∀ k, H.t k ∈ Set.range e) {s t : ℝ≥0} (hs : s ∈ Set.range e)
    (ht : t ∈ Set.range e) (hst : s ≤ t) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    H.integral W t ω - H.integral W s ω = ∑ i : Fin n,
      if s ≤ e i.castSucc ∧ e i.succ ≤ t then
        H.eval (e i.succ) ω * (W (e i.succ) ω - W (e i.castSucc) ω) else 0 := by
  set h : ℝ≥0 → ℝ := fun x => W (min x t) ω - W (min x s) ω with hh
  have h1 : H.integral W t ω - H.integral W s ω =
      ∑ k, H.ξ k ω * (h (H.t k.succ) - h (H.t k.castSucc)) := by
    simp only [PSI.integral, ← sum_sub_distrib, hh]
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
variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
lemma bc_measurable (hB : IsFBrownian P 𝓕 B) (s : ℝ≥0) (j : Fin d) :
    Measurable (fun ω => B s ω j) := (measurable_pi_apply j).comp (bmeas hB s)
lemma bc_sm (hB : IsFBrownian P 𝓕 B) {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) :
    StronglyMeasurable[𝓕 t] (fun ω => B s ω j) :=
  ((measurable_pi_apply j).comp (bm_measurable_filtration hB hst).measurable).stronglyMeasurable
lemma indep_incr (hB : IsFBrownian P 𝓕 B) {a b : ℝ≥0} (hab : a ≤ b) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[𝓕 a] Y) (φ : (Fin d → ℝ) → ℝ)
    (hφ : Measurable φ) : IndepFun Y (fun ω => φ (B b ω - B a ω)) P := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (bm_indep_increment hB hab) hY.measurable.comap_le) ?_
  exact (hφ.comp (comap_measurable (fun ω => B b ω - B a ω))).comap_le
lemma incr_moment (hB : IsFBrownian P 𝓕 B) {a b : ℝ≥0} (hab : a ≤ b) (j : Fin d) (m : ℕ) :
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
lemma indep_prod_integrable (hB : IsFBrownian P 𝓕 B) {a b : ℝ≥0} (hab : a ≤ b) (j : Fin d)
    {Y : Ω → ℝ} (hY : StronglyMeasurable[𝓕 a] Y) (hYi : Integrable Y P)
    (m : ℕ) :
    Integrable (fun ω => Y ω * (B b ω j - B a ω j) ^ m) P ∧
    ∫ ω, Y ω * (B b ω j - B a ω j) ^ m ∂P = (∫ ω, Y ω ∂P) * gmom ((b : ℝ) - a) m := by
  have hind : IndepFun Y (fun ω => (B b ω j - B a ω j) ^ m) P :=
    indep_incr hB hab hY (fun x => (x j) ^ m) (by fun_prop)
  obtain ⟨hi, he⟩ := incr_moment hB hab j m
  refine ⟨hind.integrable_mul hYi hi, ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral hYi.aestronglyMeasurable hi.aestronglyMeasurable, he]
lemma incr_cross (hB : IsFBrownian P 𝓕 B) {a b : ℝ≥0} (hab : a ≤ b) (j j' : Fin d) :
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
lemma sint_one (hB : IsFBrownian P 𝓕 B) {a b : ℝ≥0} (hab : a ≤ b) (j : Fin d) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[𝓕 a] Y) (hYi : Integrable Y P) {A : Set Ω}
    (hA : MeasurableSet[𝓕 a] A) :
    ∫ ω in A, Y ω * (B b ω j - B a ω j) ∂P = 0 := by
  have hAm : MeasurableSet A := 𝓕.le a A hA
  rw [← integral_indicator hAm]
  have e1 : A.indicator (fun ω => Y ω * (B b ω j - B a ω j)) =
      fun ω => A.indicator Y ω * (B b ω j - B a ω j) ^ 1 := by
    ext ω; by_cases h : ω ∈ A <;> simp [h]
  rw [e1, (indep_prod_integrable hB hab j (hY.indicator hA) (hYi.indicator hAm) 1).2, gmom_one,
    mul_zero]
lemma sint_two (hB : IsFBrownian P 𝓕 B) {a b : ℝ≥0} (hab : a ≤ b) (j j' : Fin d) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[𝓕 a] Y) (hYi : Integrable Y P) :
    Integrable (fun ω => Y ω * ((B b ω j - B a ω j) * (B b ω j' - B a ω j'))) P ∧
    ∀ A, MeasurableSet[𝓕 a] A →
      ∫ ω in A, Y ω * ((B b ω j - B a ω j) * (B b ω j' - B a ω j')) ∂P =
        (∫ ω in A, Y ω ∂P) * (if j = j' then (b : ℝ) - a else 0) := by
  have hind : ∀ Y' : Ω → ℝ, StronglyMeasurable[𝓕 a] Y' →
      IndepFun Y' (fun ω => (B b ω j - B a ω j) * (B b ω j' - B a ω j')) P := fun Y' h =>
    indep_incr hB hab h (fun x => x j * x j') (by fun_prop)
  obtain ⟨hc1, hc2⟩ := incr_cross hB hab j j'
  refine ⟨(hind Y hY).integrable_mul hYi hc1, fun A hA => ?_⟩
  have hAm : MeasurableSet A := 𝓕.le a A hA
  rw [← integral_indicator hAm, ← integral_indicator hAm]
  have e1 : A.indicator (fun ω => Y ω * ((B b ω j - B a ω j) * (B b ω j' - B a ω j'))) =
      fun ω => A.indicator Y ω * ((B b ω j - B a ω j) * (B b ω j' - B a ω j')) := by
    ext ω; by_cases h : ω ∈ A <;> simp [h]
  rw [e1, (hind _ (hY.indicator hA)).integral_fun_mul_eq_mul_integral
    (hYi.indicator hAm).aestronglyMeasurable hc1.aestronglyMeasurable, hc2]
lemma offdiag (hB : IsFBrownian P 𝓕 B) {a b c' d' : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c')
    (hcd : c' ≤ d') {s : ℝ≥0} (hsa : s ≤ a) (j j' : Fin d) {U Z : Ω → ℝ}
    (hU : StronglyMeasurable[𝓕 a] U)
    (hZ : StronglyMeasurable[𝓕 c'] Z)
    (hU2 : Integrable (fun ω => U ω ^ 2) P) (hZ2 : Integrable (fun ω => Z ω ^ 2) P) :
    Integrable (fun ω => (U ω * (B b ω j - B a ω j)) * (Z ω * (B d' ω j' - B c' ω j'))) P ∧
    ∀ A, MeasurableSet[𝓕 s] A →
      ∫ ω in A, (U ω * (B b ω j - B a ω j)) * (Z ω * (B d' ω j' - B c' ω j')) ∂P = 0 := by
  have hF : ∀ {x y : ℝ≥0}, x ≤ y → 𝓕 x ≤ 𝓕 y :=
    fun h => 𝓕.mono h
  have hD : StronglyMeasurable[𝓕 c'] (fun ω => B b ω j - B a ω j) :=
    sm_sub (bc_sm hB hbc j) (bc_sm hB (hab.trans hbc) j)
  have hY : StronglyMeasurable[𝓕 c']
      (fun ω => Z ω * (U ω * (B b ω j - B a ω j))) :=
    sm_mul hZ (sm_mul (hU.mono (hF (hab.trans hbc))) hD)
  have hUD2 : Integrable (fun ω => (U ω * (B b ω j - B a ω j)) ^ 2) P := by
    refine (indep_prod_integrable hB hab j (sm_pow hU 2) hU2 2).1.congr
      (Eventually.of_forall fun ω => ?_)
    simp only [mul_pow]
  have hYi : Integrable (fun ω => Z ω * (U ω * (B b ω j - B a ω j))) P :=
    int_mul_of_sq hZ2 hUD2 (hY.mono (𝓕.le c')).aestronglyMeasurable
  have e1 : (fun ω => (U ω * (B b ω j - B a ω j)) * (Z ω * (B d' ω j' - B c' ω j'))) =
      fun ω => (Z ω * (U ω * (B b ω j - B a ω j))) * (B d' ω j' - B c' ω j') := by
    ext ω; ring
  rw [e1]
  refine ⟨by simpa only [pow_one] using (indep_prod_integrable hB hcd j' hY hYi 1).1,
    fun A hA => ?_⟩
  exact sint_one hB hcd j' hY hYi (hF (hsa.trans (hab.trans hbc)) A hA)
lemma diag (hB : IsFBrownian P 𝓕 B) {a b : ℝ≥0} (hab : a ≤ b) {s : ℝ≥0} (hsa : s ≤ a)
    (j j' : Fin d) {U Z : Ω → ℝ}
    (hU : StronglyMeasurable[𝓕 a] U)
    (hZ : StronglyMeasurable[𝓕 a] Z)
    (hU2 : Integrable (fun ω => U ω ^ 2) P) (hZ2 : Integrable (fun ω => Z ω ^ 2) P) :
    Integrable (fun ω => (U ω * (B b ω j - B a ω j)) * (Z ω * (B b ω j' - B a ω j'))) P ∧
    ∀ A, MeasurableSet[𝓕 s] A →
      ∫ ω in A, (U ω * (B b ω j - B a ω j)) * (Z ω * (B b ω j' - B a ω j')) ∂P =
        (∫ ω in A, U ω * Z ω ∂P) * (if j = j' then (b : ℝ) - a else 0) := by
  have hY : StronglyMeasurable[𝓕 a] (fun ω => U ω * Z ω) := sm_mul hU hZ
  have hYi : Integrable (fun ω => U ω * Z ω) P :=
    int_mul_of_sq hU2 hZ2 (hY.mono (𝓕.le a)).aestronglyMeasurable
  have e1 : (fun ω => (U ω * (B b ω j - B a ω j)) * (Z ω * (B b ω j' - B a ω j'))) =
      fun ω => (U ω * Z ω) * ((B b ω j - B a ω j) * (B b ω j' - B a ω j')) := by
    ext ω; ring
  rw [e1]
  obtain ⟨h1, h2⟩ := sint_two hB hab j j' hY hYi
  exact ⟨h1, fun A hA => h2 A (𝓕.mono hsa A hA)⟩
lemma pair_term (hB : IsFBrownian P 𝓕 B) {n : ℕ} {e : Fin (n + 1) → ℝ≥0} (he : StrictMono e)
    {s t : ℝ≥0} (j j' : Fin d) (η η' : Fin n → Ω → ℝ)
    (hη : ∀ i, StronglyMeasurable[𝓕 (e i.castSucc)] (η i))
    (hη' : ∀ i, StronglyMeasurable[𝓕 (e i.castSucc)] (η' i))
    (hη2 : ∀ i, Integrable (fun ω => η i ω ^ 2) P)
    (hη2' : ∀ i, Integrable (fun ω => η' i ω ^ 2) P) (i k : Fin n) :
    Integrable (fun ω => (if s ≤ e i.castSucc ∧ e i.succ ≤ t then
        η i ω * (B (e i.succ) ω j - B (e i.castSucc) ω j) else 0) *
      (if s ≤ e k.castSucc ∧ e k.succ ≤ t then
        η' k ω * (B (e k.succ) ω j' - B (e k.castSucc) ω j') else 0)) P ∧
    ∀ A, MeasurableSet[𝓕 s] A →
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
lemma integral_at_zero {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (H : PSI 𝓕 P T)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : H.integral W 0 ω = 0 := by
  simp only [PSI.integral]
  refine sum_eq_zero fun i _ => ?_
  rw [min_eq_right (by positivity), min_eq_right (by positivity), sub_self, mul_zero]
lemma eta_sq {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (H : PSI 𝓕 P T) (s : ℝ≥0) :
    Integrable (fun ω => H.eval s ω ^ 2) P :=
  (memLp_two_iff_integrable_sq (eval_measurable H _).aestronglyMeasurable).1
    (eval_memLp H (xi_memLp2 H) _)
end BM
section StepMoment
variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
lemma step_moment (hB : IsFBrownian P 𝓕 B) {a b : ℝ≥0} (hab : a ≤ b) (j : Fin d) {k : ℕ}
    (hk : 1 ≤ k) {M ξ : Ω → ℝ} (hM : StronglyMeasurable[𝓕 a] M)
    (hξ : StronglyMeasurable[𝓕 a] ξ)
    (hM2 : Integrable (fun ω => |M ω| ^ (2 * k)) P)
    (hξ2 : Integrable (fun ω => |ξ ω| ^ (2 * k)) P) :
    Integrable (fun ω => |M ω + ξ ω * (B b ω j - B a ω j)| ^ (2 * k)) P ∧
    (∫ ω, |M ω + ξ ω * (B b ω j - B a ω j)| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) ≤
      (∫ ω, |M ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) +
        2 * k ^ 2 * ((b : ℝ) - a) * (∫ ω, |ξ ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) := by
  have hG1 := bc_measurable hB b j
  have hG2 := bc_measurable hB a j
  have hMm : Measurable M := (hM.mono (𝓕.le a)).measurable
  have hξm : Measurable ξ := (hξ.mono (𝓕.le a)).measurable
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
variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
lemma inc_core (hB : IsFBrownian P 𝓕 B) {T : ℝ≥0}
    (H : PSI 𝓕 P T) (j : Fin d) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun ω => H.integral (fun s ω => B s ω j) t ω -
      H.integral (fun s ω => B s ω j) s ω) P ∧
    ∀ A, MeasurableSet[𝓕 s] A →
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
      (𝓕.mono hc.1 A hA)
  · simp only [if_neg hc, integral_zero]
lemma cov_core (hB : IsFBrownian P 𝓕 B) {T : ℝ≥0}
    (H H' : PSI 𝓕 P T) (j j' : Fin d) {s t : ℝ≥0}
    (hst : s ≤ t) :
    Integrable (fun ω => (H.integral (fun s ω => B s ω j) t ω -
        H.integral (fun s ω => B s ω j) s ω) *
      (H'.integral (fun s ω => B s ω j') t ω - H'.integral (fun s ω => B s ω j') s ω)) P ∧
    Integrable (fun ω => if j = j' then
        ∫ r in Set.Ioc (s : ℝ) t, H.eval r.toNNReal ω * H'.eval r.toNNReal ω else 0) P ∧
    ∀ A, MeasurableSet[𝓕 s] A →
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
lemma moment_induct (hB : IsFBrownian P 𝓕 B) {n : ℕ} {e : Fin (n + 1) → ℝ≥0}
    (he : StrictMono e) (j : Fin d) {k : ℕ} (hk : 1 ≤ k) (ζ : Fin n → Ω → ℝ)
    (hζ : ∀ i, StronglyMeasurable[𝓕 (e i.castSucc)] (ζ i))
    (hζ2 : ∀ i, Integrable (fun ω => |ζ i ω| ^ (2 * k)) P) :
    ∀ m (hm : m ≤ n),
      StronglyMeasurable[𝓕 (e ⟨m, by omega⟩)]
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
    have h1' : StronglyMeasurable[𝓕 (e (⟨m, hmn⟩ : Fin n).castSucc)]
        (fun ω => psumR (fun i => ζ i ω * (B (e i.succ) ω j - B (e i.castSucc) ω j)) m) := h1
    have hle : e (⟨m, hmn⟩ : Fin n).castSucc ≤ e (⟨m, hmn⟩ : Fin n).succ :=
      (he Fin.castSucc_lt_succ).le
    obtain ⟨hi, hN⟩ := step_moment hB hle j hk h1' (hζ ⟨m, hmn⟩) h2 (hζ2 ⟨m, hmn⟩)
    simp only [psumR_succ _ hmn]
    refine ⟨?_, hi, hN.trans (by linarith)⟩
    have : StronglyMeasurable[𝓕 (e (⟨m, hmn⟩ : Fin n).succ)] (fun ω =>
        psumR (fun i => ζ i ω * (B (e i.succ) ω j - B (e i.castSucc) ω j)) m +
          ζ ⟨m, hmn⟩ ω * (B (e (⟨m, hmn⟩ : Fin n).succ) ω j -
            B (e (⟨m, hmn⟩ : Fin n).castSucc) ω j)) :=
      sm_add (h1'.mono (𝓕.mono hle))
        (sm_mul ((hζ ⟨m, hmn⟩).mono (𝓕.mono hle))
          (sm_sub (bc_sm hB le_rfl j) (bc_sm hB hle j)))
    exact this
end Core
end Step
theorem simple_add {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (H H' : PSI 𝓕 P T) (c : ℝ) :
    ∃ G : PSI 𝓕 P T, (∀ s ω, G.eval s ω = H.eval s ω + c * H'.eval s ω) ∧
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
  let G : PSI 𝓕 P T :=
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
    simp only [PSI.integral]
    rw [Step.refine_sum H he hH (fun x => W (min x u) ω) ω,
      Step.refine_sum H' he hH' (fun x => W (min x u) ω) ω, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · exact (Step.eval_memLp H hq _).add ((Step.eval_memLp H' hq' _).const_mul c)
theorem simple_eval_progressive {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (H : PSI 𝓕 P T) : IsStronglyProgressive 𝓕 H.eval := by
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
variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
theorem simple_integral_adapted (hB : IsFBrownian P 𝓕 B) {T : ℝ≥0}
    (H : PSI 𝓕 P T) (j : Fin d) (t : ℝ≥0) :
    StronglyMeasurable[𝓕 t] (H.integral (fun s ω => B s ω j) t) := by
  show StronglyMeasurable[𝓕 t] (fun ω => ∑ i : Fin H.r,
    H.ξ i ω * (B (min (H.t i.succ) t) ω j - B (min (H.t i.castSucc) t) ω j))
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  by_cases h : H.t i.castSucc ≤ t
  · exact Step.sm_mul ((H.meas i).mono (𝓕.mono h))
      (Step.sm_sub (Step.bc_sm hB (min_le_right _ _) j) (Step.bc_sm hB (min_le_right _ _) j))
  · have h1 : t ≤ H.t i.castSucc := le_of_lt (lt_of_not_ge h)
    have h' : t ≤ H.t i.succ := h1.trans (H.mono Fin.castSucc_lt_succ.le)
    simp only [min_eq_right h', min_eq_right h1, sub_self, mul_zero]
    exact stronglyMeasurable_const
theorem simple_integral_memLp (hB : IsFBrownian P 𝓕 B) {T : ℝ≥0}
    (H : PSI 𝓕 P T) (j : Fin d) (t : ℝ≥0) :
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
theorem simple_isometry (hB : IsFBrownian P 𝓕 B) {T : ℝ≥0}
    (H H' : PSI 𝓕 P T) (j j' : Fin d) {t : ℝ≥0} (ht : t ≤ T) :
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
theorem simple_condExp_increment (hB : IsFBrownian P 𝓕 B) {T : ℝ≥0}
    (H : PSI 𝓕 P T) (j : Fin d) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : t ≤ T) :
    P[fun ω => H.integral (fun s ω => B s ω j) t ω - H.integral (fun s ω => B s ω j) s ω
      | 𝓕 s] =ᵐ[P] 0 := by
  obtain ⟨hint, hset⟩ := Step.inc_core hB H j hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) hint
    (g := 0) (fun _ _ _ => integrableOn_zero) (fun A hA _ => ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rw [hset A hA]; simp
theorem simple_condExp_cov (hB : IsFBrownian P 𝓕 B) {T : ℝ≥0}
    (H H' : PSI 𝓕 P T) (j j' : Fin d) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : t ≤ T) :
    P[fun ω => (H.integral (fun s ω => B s ω j) t ω - H.integral (fun s ω => B s ω j) s ω) *
        (H'.integral (fun s ω => B s ω j') t ω - H'.integral (fun s ω => B s ω j') s ω)
      | 𝓕 s] =ᵐ[P]
    P[fun ω => if j = j' then
        ∫ r in Set.Ioc (s : ℝ) t, H.eval r.toNNReal ω * H'.eval r.toNNReal ω else 0
      | 𝓕 s] := by
  obtain ⟨h1, h2, h3⟩ := Step.cov_core hB H H' j j' hst
  have hm := 𝓕.le s
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm h1
    (fun _ _ _ => integrable_condExp.integrableOn) (fun A hA _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_condExp hm h2 hA, h3 A hA]
namespace ItoAux
noncomputable def pm (P : Measure Ω) (t : ℝ≥0) : Measure (ℝ × Ω) :=
  (volume.restrict (Set.Icc (0 : ℝ) t)).prod P
theorem prog_aesm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {F : ℝ≥0 → Ω → E} (hF : IsStronglyProgressive 𝓕 F) (t : ℝ≥0) :
    AEStronglyMeasurable (fun q : ℝ × Ω => F q.1.toNNReal q.2) (pm P t) := by
  have h := hF t
  let φ : ℝ × Ω → Set.Iic t × Ω := fun q => (⟨min q.1.toNNReal t, Set.mem_Iic.2 (min_le_right _ _)⟩, q.2)
  have hφ : @Measurable _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 t)) φ := by
    refine @Measurable.prodMk _ _ _ _ Subtype.instMeasurableSpace (𝓕 t) _ _ ?_ ?_
    · exact (measurable_fst.real_toNNReal.min measurable_const).subtype_mk
    · exact Measurable.mono measurable_snd le_rfl (𝓕.le t)
  have hs : StronglyMeasurable (fun q => F (φ q).1 (φ q).2) := h.comp_measurable hφ
  refine hs.aestronglyMeasurable.congr ?_
  have : ∀ᵐ q ∂(pm P t), q.1 ∈ Set.Icc (0 : ℝ) t :=
    (Measure.quasiMeasurePreserving_fst).ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [this] with q hq
  have : min q.1.toNNReal t = q.1.toNNReal := by
    apply min_eq_left
    rw [Real.toNNReal_le_iff_le_coe]; exact hq.2
  simp only [φ, this]
theorem nested_eq (P : Measure Ω) [SFinite P] (t : ℝ≥0) (G : ℝ × Ω → ℝ≥0∞)
    (hG : AEMeasurable G (pm P t)) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) t, G (s, ω) ∂volume ∂P = ∫⁻ q, G q ∂(pm P t) :=
  (lintegral_prod_symm G hG).symm
theorem lint_sq_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α)
    (f : α → E) : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
theorem prog_sub {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {F G : ℝ≥0 → Ω → E} (hF : IsStronglyProgressive 𝓕 F) (hG : IsStronglyProgressive 𝓕 G) :
    IsStronglyProgressive 𝓕 (fun s ω => F s ω - G s ω) := fun i => (hF i).sub (hG i)
theorem prog_add {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {F G : ℝ≥0 → Ω → E} (hF : IsStronglyProgressive 𝓕 F) (hG : IsStronglyProgressive 𝓕 G) :
    IsStronglyProgressive 𝓕 (fun s ω => F s ω + G s ω) := fun i => (hF i).add (hG i)
theorem prog_N2_eq {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {F : ℝ≥0 → Ω → E} (hF : IsStronglyProgressive 𝓕 F) (t : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) t, ‖F s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P =
      eLpNorm (fun q : ℝ × Ω => F q.1.toNNReal q.2) 2 (pm P t) ^ 2 := by
  rw [nested_eq P t (fun q => ‖F q.1.toNNReal q.2‖ₑ ^ 2)
    ((prog_aesm hF t).enorm.pow_const 2), lint_sq_eq]
theorem tendsto_sq_iff (a : ℕ → ℝ≥0∞) :
    Tendsto (fun m => a m ^ 2) atTop (𝓝 0) ↔ Tendsto a atTop (𝓝 0) := by
  constructor
  · intro h
    have hc : Continuous (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) :=
      ENNReal.continuous_rpow_const
    have := (hc.tendsto 0).comp h
    simp only [Function.comp_def] at this
    convert this using 2 with m
    · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    · simp
  · intro h
    have := ((ENNReal.continuous_pow 2).tendsto 0).comp h
    simpa [Function.comp_def] using this
theorem tendsto_of_le_add {a b c : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ m, c m ≤ a m + b m) : Tendsto c atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ha.add hb)
    (fun _ => zero_le) h
noncomputable def zeroSI (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    PSI 𝓕 P T where
  r := 1
  t := fun i => if i = 0 then 0 else T
  mono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  start := by simp
  finish := by simp
  ξ := fun _ _ => 0
  meas := fun _ => stronglyMeasurable_const
  sq := by simp
@[simp] theorem zeroSI_eval (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (s : ℝ≥0)
    (ω : Ω) : (zeroSI 𝓕 P T).eval s ω = 0 := by
  simp [PSI.eval, zeroSI]
@[simp] theorem zeroSI_integral (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : (zeroSI 𝓕 P T).integral W t ω = 0 := by
  simp [PSI.integral, zeroSI]
theorem simple_integral_measurable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, Measurable (W t)) (G : PSI 𝓕 P T) (u : ℝ≥0) :
    Measurable (G.integral W u) := by
  unfold PSI.integral
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact ((G.meas i).mono (𝓕.le _)).measurable.mul ((hW _).sub (hW _))
theorem simple_integral_zero {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (W : ℝ≥0 → Ω → ℝ) (G : PSI 𝓕 P T) (ω : Ω) : G.integral W 0 ω = 0 := by
  simp [PSI.integral]
theorem L2F_eLp {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {F : ℝ≥0 → Ω → E} (hL : L2F 𝓕 P T F) :
    eLpNorm (fun q : ℝ × Ω => F q.1.toNNReal q.2) 2 (pm P T) < ⊤ := by
  have h := hL.2
  rw [prog_N2_eq hL.1 T] at h
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  simp [hc] at h
theorem lint_pow_eq {α ε : Type*} [MeasurableSpace α] [ENorm ε] (μ : Measure α)
    (f : α → ε) (n : ℕ) (hn : n ≠ 0) :
    ∫⁻ a, ‖f a‖ₑ ^ n ∂μ = eLpNorm f n μ ^ n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hn) (by simp),
    ENNReal.toReal_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / (n : ℝ))), ← ENNReal.rpow_mul,
    one_div_mul_cancel hn', ENNReal.rpow_one]
  simp_rw [ENNReal.rpow_natCast]
theorem lt_top_of_pow {x : ℝ≥0∞} {n : ℕ} (hn : n ≠ 0) (h : x ^ n < ⊤) : x < ⊤ := by
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  simp [hc, hn] at h
theorem tendsto_pow_iff (a : ℕ → ℝ≥0∞) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun m => a m ^ n) atTop (𝓝 0) ↔ Tendsto a atTop (𝓝 0) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  constructor
  · intro h
    have hc : Continuous (fun x : ℝ≥0∞ => x ^ (1 / (n : ℝ))) := ENNReal.continuous_rpow_const
    have := (hc.tendsto 0).comp h
    simp only [Function.comp_def] at this
    convert this using 2 with m
    · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hn'.ne',
        ENNReal.rpow_one]
    · rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hn')]
  · intro h
    have := ((ENNReal.continuous_pow n).tendsto 0).comp h
    simpa [Function.comp_def, hn] using this
theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
theorem le_of_sq_le_mul {a b c : ℝ≥0∞} (h : a ^ 2 ≤ c * b ^ 2) : a ≤ c ^ (1 / 2 : ℝ) * b := by
  have := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [rpow_half_sq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_half_sq] at this
theorem eq_of_sq_eq {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b := by
  rw [← rpow_half_sq a, h, rpow_half_sq]
theorem int_mul_self {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) : ∫ a, f a * f a ∂μ = (eLpNorm f 2 μ ^ 2).toReal := by
  rw [← lint_sq_eq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun a => mul_self_nonneg _)
    (hf.mul hf)]
  congr 1
  refine lintegral_congr fun a => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
theorem int_abs_pow {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (n : ℕ) (hn : n ≠ 0) :
    ∫ a, |f a| ^ n ∂μ = (eLpNorm f n μ ^ n).toReal := by
  rw [← lint_pow_eq μ f n hn, integral_eq_lintegral_of_nonneg_ae (f := fun a => |f a| ^ n)
    (ae_of_all _ fun a => by positivity) ((continuous_abs.comp_aestronglyMeasurable hf).pow n)]
  congr 1
  refine lintegral_congr fun a => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
theorem moment_real_eq {P : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {k : ℕ}
    (hk : 1 ≤ k) :
    (∫ ω, |f ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) =
      (eLpNorm f ((2 * k : ℕ) : ℝ≥0∞) P ^ 2).toReal := by
  have h2k : 2 * k ≠ 0 := by omega
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [int_abs_pow hf (2 * k) h2k, ENNReal.toReal_rpow, ← ENNReal.rpow_natCast _ (2 * k),
    ← ENNReal.rpow_mul]
  congr 1
  rw [show ((2 * k : ℕ) : ℝ) * (1 / (k : ℝ)) = ((2 : ℕ) : ℝ) by push_cast; field_simp,
    ENNReal.rpow_natCast]
theorem holder2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1) hf hg
    (fun x y : ℝ => x * y) 1 (ae_of_all _ fun x => by rw [one_mul, nnnorm_mul])
  simpa using this
theorem prod_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    {fs gs : ℕ → α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hfs : ∀ m, MemLp (fs m) 2 μ)
    (hgs : ∀ m, MemLp (gs m) 2 μ)
    (cf : Tendsto (fun m => eLpNorm (fun x => fs m x - f x) 2 μ) atTop (𝓝 0))
    (cg : Tendsto (fun m => eLpNorm (fun x => gs m x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm (fun x => fs m x * gs m x - f x * g x) 1 μ) atTop (𝓝 0) := by
  have key : ∀ m, eLpNorm (fun x => fs m x * gs m x - f x * g x) 1 μ ≤
      eLpNorm (fun x => fs m x - f x) 2 μ * (eLpNorm (fun x => gs m x - g x) 2 μ +
        eLpNorm g 2 μ) + eLpNorm f 2 μ * eLpNorm (fun x => gs m x - g x) 2 μ := by
    intro m
    have e : (fun x => fs m x * gs m x - f x * g x) =
        (fun x => (fs m x - f x) * gs m x) + fun x => f x * (gs m x - g x) := by
      funext x; simp only [Pi.add_apply]; ring
    have ha : AEStronglyMeasurable (fun x => fs m x - f x) μ := (hfs m).1.sub hf.1
    have hb : AEStronglyMeasurable (fun x => gs m x - g x) μ := (hgs m).1.sub hg.1
    rw [e]
    refine (eLpNorm_add_le (ha.mul (hgs m).1) (hf.1.mul hb) le_rfl).trans (add_le_add ?_ ?_)
    · refine (holder2 ha (hgs m).1).trans ?_
      gcongr
      calc eLpNorm (gs m) 2 μ = eLpNorm ((fun x => gs m x - g x) + g) 2 μ := by
            congr 1; funext x; simp
        _ ≤ _ := eLpNorm_add_le hb hg.1 one_le_two
    · exact holder2 hf.1 hb
  have hG : eLpNorm g 2 μ ≠ ⊤ := hg.2.ne
  have hF : eLpNorm f 2 μ ≠ ⊤ := hf.2.ne
  have h1 : Tendsto (fun m => eLpNorm (fun x => gs m x - g x) 2 μ + eLpNorm g 2 μ) atTop
      (𝓝 (0 + eLpNorm g 2 μ)) := cg.add tendsto_const_nhds
  have h2 := ENNReal.Tendsto.mul cf (Or.inr (by simpa using hG)) h1 (Or.inr ENNReal.zero_ne_top)
  have h3 := ENNReal.Tendsto.const_mul cg (Or.inr hF)
  have hu := h2.add h3
  simp only [zero_mul, mul_zero, add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) key
theorem int_conv_of_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ}
    {Fs : ℕ → α → ℝ} (hF : Integrable F μ) (hFs : ∀ m, Integrable (Fs m) μ)
    (h : Tendsto (fun m => eLpNorm (fun x => Fs m x - F x) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ a, Fs m a ∂μ) atTop (𝓝 (∫ a, F a ∂μ)) := by
  refine tendsto_integral_of_L1 F hF.1 (Eventually.of_forall hFs) ?_
  simpa [eLpNorm_one_eq_lintegral_enorm] using h
theorem condExp_lim {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {m : MeasurableSpace α} {X Y : α → ℝ} {Xs Ys : ℕ → α → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ) (hXs : ∀ n, Integrable (Xs n) μ)
    (hYs : ∀ n, Integrable (Ys n) μ)
    (cX : Tendsto (fun n => eLpNorm (fun x => Xs n x - X x) 1 μ) atTop (𝓝 0))
    (cY : Tendsto (fun n => eLpNorm (fun x => Ys n x - Y x) 1 μ) atTop (𝓝 0))
    (h : ∀ n, μ[Xs n | m] =ᵐ[μ] μ[Ys n | m]) : μ[X | m] =ᵐ[μ] μ[Y | m] := by
  have key : ∀ n, eLpNorm (μ[X | m] - μ[Y | m]) 1 μ ≤
      eLpNorm (fun x => Xs n x - X x) 1 μ + eLpNorm (fun x => Ys n x - Y x) 1 μ := by
    intro n
    have e1 : μ[Xs n - X | m] =ᵐ[μ] μ[Xs n | m] - μ[X | m] := condExp_sub (hXs n) hX m
    have e2 : μ[Ys n - Y | m] =ᵐ[μ] μ[Ys n | m] - μ[Y | m] := condExp_sub (hYs n) hY m
    have e3 : μ[X | m] - μ[Y | m] =ᵐ[μ] μ[Ys n - Y | m] - μ[Xs n - X | m] := by
      filter_upwards [e1, e2, h n] with ω h1 h2 h3
      simp only [Pi.sub_apply] at h1 h2 ⊢
      rw [h1, h2, h3]; ring
    rw [eLpNorm_congr_ae e3]
    refine (eLpNorm_sub_le (MeasureTheory.integrable_condExp (m := m) (μ := μ)
      (f := Ys n - Y)).1 (MeasureTheory.integrable_condExp (m := m) (μ := μ)
      (f := Xs n - X)).1 le_rfl).trans ?_
    rw [add_comm]
    exact add_le_add (eLpNorm_condExp_le_eLpNorm _ le_rfl)
      (eLpNorm_condExp_le_eLpNorm _ le_rfl)
  have hz : eLpNorm (μ[X | m] - μ[Y | m]) 1 μ = 0 := by
    have hlim : Tendsto (fun n => eLpNorm (fun x => Xs n x - X x) 1 μ +
        eLpNorm (fun x => Ys n x - Y x) 1 μ) atTop (𝓝 0) := by simpa using cX.add cY
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim key)
  rw [eLpNorm_eq_zero_iff ((MeasureTheory.integrable_condExp (m := m) (μ := μ) (f := X)).1.sub
    (MeasureTheory.integrable_condExp (m := m) (μ := μ) (f := Y)).1) one_ne_zero] at hz
  filter_upwards [hz] with ω hω
  simpa [sub_eq_zero] using hω
theorem sub_conv {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    {fs gs : ℕ → α → ℝ} (hfs : ∀ n, AEStronglyMeasurable (fs n) μ)
    (hgs : ∀ n, AEStronglyMeasurable (gs n) μ) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ)
    (cf : Tendsto (fun n => eLpNorm (fun ω => fs n ω - f ω) 2 μ) atTop (𝓝 0))
    (cg : Tendsto (fun n => eLpNorm (fun ω => gs n ω - g ω) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun ω => (fs n ω - gs n ω) - (f ω - g ω)) 2 μ) atTop
      (𝓝 0) := by
  refine tendsto_of_le_add cf cg (fun n => ?_)
  calc eLpNorm (fun ω => (fs n ω - gs n ω) - (f ω - g ω)) 2 μ
      = eLpNorm ((fun ω => fs n ω - f ω) - fun ω => gs n ω - g ω) 2 μ := by
        congr 1; funext ω; simp only [Pi.sub_apply]; ring
    _ ≤ _ := eLpNorm_sub_le ((hfs n).sub hf) ((hgs n).sub hg) one_le_two
theorem pm_mono (P : Measure Ω) [SFinite P] {t T : ℝ≥0} (ht : t ≤ T) : pm P t ≤ pm P T :=
  Measure.prod_mono (Measure.restrict_mono (Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht))
    le_rfl) le_rfl
theorem ioc_sub {s t T : ℝ≥0} (ht : t ≤ T) : Set.Ioc (s : ℝ) t ⊆ Set.Icc 0 T :=
  fun x hx => ⟨(NNReal.coe_nonneg s).trans hx.1.le, hx.2.trans (by exact_mod_cast ht)⟩
theorem ioc_integrable {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0} {F : ℝ × Ω → ℝ}
    (hF : Integrable F (pm P T)) {s t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun ω => ∫ r in Set.Ioc (s : ℝ) t, F (r, ω)) P := by
  have hle : (volume.restrict (Set.Ioc (s : ℝ) t)).prod P ≤ pm P T :=
    Measure.prod_mono (Measure.restrict_mono (ioc_sub ht) le_rfl) le_rfl
  exact (hF.mono_measure hle).integral_prod_right
theorem ioc_bound {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0} {F G : ℝ × Ω → ℝ}
    (hF : Integrable F (pm P T)) (hG : Integrable G (pm P T)) {s t : ℝ≥0} (ht : t ≤ T) :
    eLpNorm (fun ω => (∫ r in Set.Ioc (s : ℝ) t, F (r, ω)) - ∫ r in Set.Ioc (s : ℝ) t, G (r, ω))
      1 P ≤ eLpNorm (fun q => F q - G q) 1 (pm P T) := by
  have hle : volume.restrict (Set.Ioc (s : ℝ) t) ≤ volume.restrict (Set.Icc (0 : ℝ) T) :=
    Measure.restrict_mono (ioc_sub ht) le_rfl
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm,
    ← nested_eq P T (fun q => ‖F q - G q‖ₑ) ((hF.1.sub hG.1).enorm)]
  refine lintegral_mono_ae ?_
  filter_upwards [hF.prod_left_ae, hG.prod_left_ae] with ω hFω hGω
  have e : (∫ r in Set.Ioc (s : ℝ) t, F (r, ω)) - ∫ r in Set.Ioc (s : ℝ) t, G (r, ω) =
      ∫ r in Set.Ioc (s : ℝ) t, (F (r, ω) - G (r, ω)) :=
    (integral_sub (hFω.mono_measure hle) (hGω.mono_measure hle)).symm
  rw [e]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  exact lintegral_mono' hle (fun r => le_rfl)
theorem xi_memLp {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (G : PSI 𝓕 P T) (i : Fin G.r) : MemLp (G.ξ i) 2 P := by
  refine ⟨((G.meas i).mono (𝓕.le _)).aestronglyMeasurable, ?_⟩
  have h := G.sq i
  rw [lint_sq_eq] at h
  exact lt_top_of_pow two_ne_zero h
theorem eval_memLp {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    (G : PSI 𝓕 P T) (t : ℝ≥0) :
    MemLp (fun q : ℝ × Ω => G.eval q.1.toNNReal q.2) 2 (pm P t) := by
  have hg : MemLp (fun q : ℝ × Ω => ∑ i, ‖G.ξ i q.2‖) 2 (pm P t) :=
    memLp_finsetSum _ (fun i _ => ((xi_memLp G i).norm).comp_snd _)
  refine hg.of_le (prog_aesm (simple_eval_progressive G) t) (ae_of_all _ fun q => ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (G.ξ i q.2))]
  simp only [PSI.eval]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simp
theorem eval_conv_iff {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive 𝓕 H) (Hs : ℕ → PSI 𝓕 P T) :
    Tendsto (fun m => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        ‖(Hs m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) atTop (𝓝 0) ↔
      Tendsto (fun m => eLpNorm (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 -
        H q.1.toNNReal q.2) 2 (pm P T)) atTop (𝓝 0) := by
  have e : ∀ m, ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        ‖(Hs m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P =
      eLpNorm (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 - H q.1.toNNReal q.2) 2
        (pm P T) ^ 2 := fun m => prog_N2_eq (prog_sub (simple_eval_progressive (Hs m)) hH) T
  simp_rw [e]
  exact tendsto_sq_iff _
theorem eval_sub_aesm {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyProgressive 𝓕 H) (G : PSI 𝓕 P T) (t : ℝ≥0) :
    AEStronglyMeasurable (fun q : ℝ × Ω => G.eval q.1.toNNReal q.2 - H q.1.toNNReal q.2)
      (pm P t) :=
  prog_aesm (prog_sub (simple_eval_progressive G) hH) t
theorem sub_tri {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}
    (hf : AEStronglyMeasurable (fun x => f x - h x) μ)
    (hg : AEStronglyMeasurable (fun x => g x - h x) μ) :
    eLpNorm (fun x => f x - g x) 2 μ ≤
      eLpNorm (fun x => f x - h x) 2 μ + eLpNorm (fun x => g x - h x) 2 μ := by
  calc eLpNorm (fun x => f x - g x) 2 μ
      = eLpNorm ((fun x => f x - h x) - fun x => g x - h x) 2 μ := by
        congr 1; funext x; simp only [Pi.sub_apply]; ring
    _ ≤ _ := eLpNorm_sub_le hf hg one_le_two
theorem L2F_memLp {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ} (hL : L2F 𝓕 P T F) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (fun q : ℝ × Ω => F q.1.toNNReal q.2) 2 (pm P t) :=
  ⟨prog_aesm hL.1 t, (eLpNorm_mono_measure _ (pm_mono P ht)).trans_lt (L2F_eLp hL)⟩
theorem prog_aesm_at {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {F : ℝ≥0 → Ω → E} (hF : IsStronglyProgressive 𝓕 F) (s : ℝ≥0) :
    AEStronglyMeasurable (F s) P :=
  ((hF.stronglyAdapted s).mono (𝓕.le s)).aestronglyMeasurable
theorem sm_limUnder {X : Type*} (mX : MeasurableSpace X) (f : ℕ → X → ℝ)
    (hf : ∀ n, StronglyMeasurable[mX] (f n)) :
    StronglyMeasurable[mX] (fun x => limUnder atTop (fun n => f n x)) :=
  StronglyMeasurable.limUnder hf
section Brownian
variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
theorem bm_coord_meas (hB : IsFBrownian P 𝓕 B) (j : Fin d) (t : ℝ≥0) :
    Measurable (fun ω => B t ω j) :=
  (measurable_pi_apply j).comp (bmeas hB t)
theorem memLp_mul_incr (hB : IsFBrownian P 𝓕 B) (j : Fin d) {n : ℕ} (hn : n ≠ 0) {a b : ℝ≥0}
    {ξ : Ω → ℝ} (hm : StronglyMeasurable[𝓕 a] ξ) (hξ : MemLp ξ n P)
    (hab : a ≤ b) :
    MemLp (fun ω => ξ ω * (B b ω j - B a ω j)) n P := by
  refine ⟨(hm.mono (𝓕.le a)).aestronglyMeasurable.mul
    ((bm_coord_meas hB j b).sub (bm_coord_meas hB j a)).aestronglyMeasurable, ?_⟩
  apply lt_top_of_pow hn
  rw [← lint_pow_eq P _ n hn]
  simp_rw [enorm_mul, mul_pow]
  have hg0 : Measurable[MeasurableSpace.comap (fun ω => B b ω - B a ω) inferInstance]
      (fun ω => B b ω - B a ω) := Measurable.of_comap_le le_rfl
  have hgv : Measurable (fun v : Fin d → ℝ => ‖v j‖ₑ ^ n) :=
    ((measurable_pi_apply j).enorm).pow_const n
  have hg : Measurable[MeasurableSpace.comap (fun ω => B b ω - B a ω) inferInstance]
      (fun ω => ‖B b ω j - B a ω j‖ₑ ^ n) := hgv.comp hg0
  have hf : Measurable[𝓕 a] (fun ω => ‖ξ ω‖ₑ ^ n) :=
    (measurable_enorm.pow_const n).comp hm.measurable
  have hmul : ∫⁻ ω, ‖ξ ω‖ₑ ^ n * ‖B b ω j - B a ω j‖ₑ ^ n ∂P =
      (∫⁻ ω, ‖ξ ω‖ₑ ^ n ∂P) * ∫⁻ ω, ‖B b ω j - B a ω j‖ₑ ^ n ∂P :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (𝓕.le a) ((bmeas hB b).sub (bmeas hB a)).comap_le
      (bm_indep_increment hB hab) hf hg
  rw [hmul]
  refine ENNReal.mul_lt_top ((lint_pow_eq P ξ n hn).trans_lt (ENNReal.pow_lt_top hξ.2)) ?_
  have hlaw := bm_increment_law hB hab j
  rw [hlaw.lintegral_comp (f := fun x : ℝ => ‖x‖ₑ ^ n) (by fun_prop)]
  have hg := memLp_id_gaussianReal' (μ := 0) (v := b - a) (n : ℝ≥0∞) (by simp)
  have := (lint_pow_eq (gaussianReal 0 (b - a)) id n hn).trans_lt (ENNReal.pow_lt_top hg.2)
  simpa using this
theorem simple_integral_memLp_pow (hB : IsFBrownian P 𝓕 B) {T : ℝ≥0}
    (G : PSI 𝓕 P T) (j : Fin d) (n : ℕ) (hn : n ≠ 0)
    (hξ : ∀ i, MemLp (G.ξ i) n P) (u : ℝ≥0) :
    MemLp (G.integral (fun s ω => B s ω j) u) n P := by
  have e : G.integral (fun s ω => B s ω j) u = fun ω => ∑ i, G.ξ i ω *
      (B (min (G.t i.succ) u) ω j - B (min (G.t i.castSucc) u) ω j) := rfl
  rw [e]
  refine memLp_finsetSum _ (fun i _ => ?_)
  show MemLp (fun ω => G.ξ i ω * (B (min (G.t i.succ) u) ω j - B (min (G.t i.castSucc) u) ω j))
    n P
  have hmono : G.t i.castSucc ≤ G.t i.succ := G.mono (Fin.castSucc_le_succ i)
  by_cases h : G.t i.castSucc ≤ u
  · rw [min_eq_left h]
    exact memLp_mul_incr hB j hn (G.meas i) (hξ i) (le_min hmono h)
  · push_neg at h
    rw [min_eq_right h.le, min_eq_right (h.le.trans hmono)]
    simp only [sub_self, mul_zero]
    exact memLp_const 0
theorem isom_eLp (hB : IsFBrownian P 𝓕 B) {T : ℝ≥0}
    (G : PSI 𝓕 P T) (j : Fin d) {t : ℝ≥0} (ht : t ≤ T) :
    eLpNorm (G.integral (fun s ω => B s ω j) t) 2 P =
      eLpNorm (fun q : ℝ × Ω => G.eval q.1.toNNReal q.2) 2 (pm P t) := by
  have h := simple_isometry hB G G j j ht
  rw [if_pos rfl] at h
  have hI := simple_integral_memLp hB G j t
  have hE := eval_memLp G t
  have h1 : ∫ ω, G.integral (fun s ω => B s ω j) t ω * G.integral (fun s ω => B s ω j) t ω ∂P
      = (eLpNorm (G.integral (fun s ω => B s ω j) t) 2 P ^ 2).toReal := int_mul_self hI.1
  have h2 : ∫ ω, ∫ s in Set.Icc (0 : ℝ) t, G.eval s.toNNReal ω * G.eval s.toNNReal ω ∂volume ∂P
      = (eLpNorm (fun q : ℝ × Ω => G.eval q.1.toNNReal q.2) 2 (pm P t) ^ 2).toReal :=
    (integral_prod_symm _ (hE.integrable_mul hE)).symm.trans (int_mul_self hE.1)
  rw [h1, h2] at h
  exact eq_of_sq_eq ((ENNReal.toReal_eq_toReal_iff' (ENNReal.pow_lt_top hI.2).ne
    (ENNReal.pow_lt_top hE.2).ne).1 h)
theorem isom_diff (hB : IsFBrownian P 𝓕 B) {T : ℝ≥0}
    (G G' : PSI 𝓕 P T) (j : Fin d) {t : ℝ≥0} (ht : t ≤ T) :
    eLpNorm (fun ω => G.integral (fun s ω => B s ω j) t ω -
        G'.integral (fun s ω => B s ω j) t ω) 2 P =
      eLpNorm (fun q : ℝ × Ω => G.eval q.1.toNNReal q.2 - G'.eval q.1.toNNReal q.2) 2
        (pm P t) := by
  obtain ⟨D, hDe, hDi, -⟩ := simple_add G G' (-1)
  have e1 : (fun ω => G.integral (fun s ω => B s ω j) t ω -
      G'.integral (fun s ω => B s ω j) t ω) = D.integral (fun s ω => B s ω j) t := by
    funext ω; rw [hDi]; ring
  have e2 : (fun q : ℝ × Ω => G.eval q.1.toNNReal q.2 - G'.eval q.1.toNNReal q.2) =
      fun q => D.eval q.1.toNNReal q.2 := by
    funext q; rw [hDe]; ring
  rw [e1, e2]
  exact isom_eLp hB D j ht
theorem approx_conv (hB : IsFBrownian P 𝓕 B) {j : Fin d} {T : ℝ≥0} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : PIto 𝓕 P T (fun s ω => B s ω j) H J)
    (Gs : ℕ → PSI 𝓕 P T)
    (hG : Tendsto (fun m => eLpNorm (fun q : ℝ × Ω => (Gs m).eval q.1.toNNReal q.2 -
      H q.1.toNNReal q.2) 2 (pm P T)) atTop (𝓝 0))
    {t : ℝ≥0} (ht : t ≤ T) :
    Tendsto (fun m => eLpNorm (fun ω => (Gs m).integral (fun s ω => B s ω j) t ω - J t ω) 2 P)
      atTop (𝓝 0) := by
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  rw [eval_conv_iff hL.1] at h1
  have h2 := h2 t ht
  simp_rw [lint_sq_eq, tendsto_sq_iff] at h2
  have hJm : AEStronglyMeasurable (J t) P :=
    ((hA t).mono (𝓕.le t)).aestronglyMeasurable
  refine tendsto_of_le_add (a := fun m => eLpNorm (fun q : ℝ × Ω => (Gs m).eval q.1.toNNReal q.2 -
      H q.1.toNNReal q.2) 2 (pm P T) + eLpNorm (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 -
      H q.1.toNNReal q.2) 2 (pm P T)) (by simpa using hG.add h1) h2 (fun m => ?_)
  beta_reduce
  have hGm := (simple_integral_measurable (bm_coord_meas hB j) (Gs m) t).aestronglyMeasurable
    (μ := P)
  have hHm := (simple_integral_measurable (bm_coord_meas hB j) (Hs m) t).aestronglyMeasurable
    (μ := P)
  have hdiff : eLpNorm (fun ω => (Gs m).integral (fun s ω => B s ω j) t ω -
      (Hs m).integral (fun s ω => B s ω j) t ω) 2 P ≤
      eLpNorm (fun q : ℝ × Ω => (Gs m).eval q.1.toNNReal q.2 - H q.1.toNNReal q.2) 2 (pm P T) +
      eLpNorm (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 - H q.1.toNNReal q.2) 2 (pm P T) := by
    rw [isom_diff hB (Gs m) (Hs m) j ht]
    have hA1 : AEStronglyMeasurable (fun q : ℝ × Ω => (Gs m).eval q.1.toNNReal q.2 -
        H q.1.toNNReal q.2) (pm P T) := eval_sub_aesm hL.1 (Gs m) T
    have hA2 : AEStronglyMeasurable (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 -
        H q.1.toNNReal q.2) (pm P T) := eval_sub_aesm hL.1 (Hs m) T
    exact (eLpNorm_mono_measure _ (pm_mono P ht)).trans
      (sub_tri (f := fun q : ℝ × Ω => (Gs m).eval q.1.toNNReal q.2)
        (g := fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2)
        (h := fun q : ℝ × Ω => H q.1.toNNReal q.2) hA1 hA2)
  calc eLpNorm (fun ω => (Gs m).integral (fun s ω => B s ω j) t ω - J t ω) 2 P
      = eLpNorm ((fun ω => (Gs m).integral (fun s ω => B s ω j) t ω -
          (Hs m).integral (fun s ω => B s ω j) t ω) +
          fun ω => (Hs m).integral (fun s ω => B s ω j) t ω - J t ω) 2 P := by
        congr 1; funext ω; simp only [Pi.add_apply]; ring
    _ ≤ _ := eLpNorm_add_le (hGm.sub hHm) (hHm.sub hJm) one_le_two
    _ ≤ _ := add_le_add hdiff le_rfl
theorem ito_memLp' (hB : IsFBrownian P 𝓕 B) {j : Fin d} {T : ℝ≥0} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : PIto 𝓕 P T (fun s ω => B s ω j) H J) {t : ℝ≥0}
    (ht : t ≤ T) : MemLp (J t) 2 P := by
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  have h2 := h2 t ht
  simp_rw [lint_sq_eq, tendsto_sq_iff] at h2
  obtain ⟨m, hm⟩ := (h2.eventually (gt_mem_nhds zero_lt_one)).exists
  have hd : MemLp (fun ω => (Hs m).integral (fun s ω => B s ω j) t ω - J t ω) 2 P :=
    ⟨(simple_integral_measurable (bm_coord_meas hB j) (Hs m) t).aestronglyMeasurable.sub
      ((hA t).mono (𝓕.le t)).aestronglyMeasurable,
      hm.trans ENNReal.one_lt_top⟩
  have := (simple_integral_memLp hB (Hs m) j t).sub hd
  convert this using 1
  funext ω; simp
end Brownian
end ItoAux
section ItoP
open ItoAux
variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  {T : ℝ≥0} {H H' J J' : ℝ≥0 → Ω → ℝ}
theorem ito_condExp_increment (hB : IsFBrownian P 𝓕 B) {j : Fin d}
    (hJ : PIto 𝓕 P T (fun s ω => B s ω j) H J)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    P[fun ω => J t ω - J s ω | 𝓕 s] =ᵐ[P] 0 := by
  have hs : s ≤ T := hst.trans ht
  have hJt := ito_memLp' hB hJ ht
  have hJs := ito_memLp' hB hJ hs
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  have ct := h2 t ht; simp_rw [lint_sq_eq, tendsto_sq_iff] at ct
  have cs := h2 s hs; simp_rw [lint_sq_eq, tendsto_sq_iff] at cs
  have hI : ∀ n u, MemLp ((Hs n).integral (fun s ω => B s ω j) u) 2 P := fun n u =>
    simple_integral_memLp hB _ j u
  have c2 := sub_conv (fun n => (hI n t).1) (fun n => (hI n s).1) hJt.1 hJs.1 ct cs
  have cX : Tendsto (fun n => eLpNorm (fun ω => ((Hs n).integral (fun s ω => B s ω j) t ω -
      (Hs n).integral (fun s ω => B s ω j) s ω) - (J t ω - J s ω)) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds c2 (fun _ => zero_le)
      (fun n => eLpNorm_le_eLpNorm_of_exponent_le one_le_two
        (((hI n t).1.sub (hI n s).1).sub (hJt.1.sub hJs.1)))
  have h0 : P[(fun _ => (0 : ℝ)) | 𝓕 s] = 0 := condExp_zero
  have := condExp_lim (m := 𝓕 s) (X := fun ω => J t ω - J s ω)
    (Y := fun _ => (0 : ℝ))
    (Xs := fun n ω => (Hs n).integral (fun s ω => B s ω j) t ω -
      (Hs n).integral (fun s ω => B s ω j) s ω) (Ys := fun _ _ => (0 : ℝ))
    ((hJt.sub hJs).integrable one_le_two) (integrable_zero _ _ P)
    (fun n => ((hI n t).sub (hI n s)).integrable one_le_two) (fun n => integrable_zero _ _ P)
    cX (Tendsto.congr (fun n => by simp) tendsto_const_nhds)
    (fun n => by
      refine (simple_condExp_increment hB (Hs n) j hst ht).trans ?_
      show (0 : Ω → ℝ) =ᵐ[P] P[(fun _ => (0 : ℝ)) | 𝓕 s]
      rw [h0])
  refine this.trans ?_
  rw [h0]
theorem ito_condExp_cov (hB : IsFBrownian P 𝓕 B) {j j' : Fin d}
    (hJ : PIto 𝓕 P T (fun s ω => B s ω j) H J)
    (hJ' : PIto 𝓕 P T (fun s ω => B s ω j') H' J')
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    P[fun ω => (J t ω - J s ω) * (J' t ω - J' s ω) | 𝓕 s] =ᵐ[P]
      P[fun ω => if j = j' then
          ∫ r in Set.Ioc (s : ℝ) t, H r.toNNReal ω * H' r.toNNReal ω else 0
        | 𝓕 s] := by
  have hs : s ≤ T := hst.trans ht
  have hJt := ito_memLp' hB hJ ht
  have hJs := ito_memLp' hB hJ hs
  have hJt' := ito_memLp' hB hJ' ht
  have hJs' := ito_memLp' hB hJ' hs
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  obtain ⟨hL', hA', Gs, g1, g2⟩ := hJ'
  have ct := h2 t ht; simp_rw [lint_sq_eq, tendsto_sq_iff] at ct
  have cs := h2 s hs; simp_rw [lint_sq_eq, tendsto_sq_iff] at cs
  have ct' := g2 t ht; simp_rw [lint_sq_eq, tendsto_sq_iff] at ct'
  have cs' := g2 s hs; simp_rw [lint_sq_eq, tendsto_sq_iff] at cs'
  have hI : ∀ n u, MemLp ((Hs n).integral (fun s ω => B s ω j) u) 2 P := fun n u =>
    simple_integral_memLp hB _ j u
  have hI' : ∀ n u, MemLp ((Gs n).integral (fun s ω => B s ω j') u) 2 P := fun n u =>
    simple_integral_memLp hB _ j' u
  have cf := sub_conv (fun n => (hI n t).1) (fun n => (hI n s).1) hJt.1 hJs.1 ct cs
  have cg := sub_conv (fun n => (hI' n t).1) (fun n => (hI' n s).1) hJt'.1 hJs'.1 ct' cs'
  have hfs : ∀ n, MemLp (fun ω => (Hs n).integral (fun s ω => B s ω j) t ω -
      (Hs n).integral (fun s ω => B s ω j) s ω) 2 P := fun n => (hI n t).sub (hI n s)
  have hgs : ∀ n, MemLp (fun ω => (Gs n).integral (fun s ω => B s ω j') t ω -
      (Gs n).integral (fun s ω => B s ω j') s ω) 2 P := fun n => (hI' n t).sub (hI' n s)
  have hf : MemLp (fun ω => J t ω - J s ω) 2 P := hJt.sub hJs
  have hg : MemLp (fun ω => J' t ω - J' s ω) 2 P := hJt'.sub hJs'
  have cX := prod_L1 hf hg hfs hgs cf cg
  have hXi : Integrable (fun ω => (J t ω - J s ω) * (J' t ω - J' s ω)) P :=
    hf.integrable_mul hg
  have hXsi : ∀ n, Integrable (fun ω => ((Hs n).integral (fun s ω => B s ω j) t ω -
      (Hs n).integral (fun s ω => B s ω j) s ω) * ((Gs n).integral (fun s ω => B s ω j') t ω -
      (Gs n).integral (fun s ω => B s ω j') s ω)) P := fun n =>
    (hfs n).integrable_mul (hgs n)
  by_cases hjj : j = j'
  · simp only [if_pos hjj]
    have hHT := L2F_memLp hL (le_refl T)
    have hHT' := L2F_memLp hL' (le_refl T)
    have hFi : Integrable (fun q : ℝ × Ω => H q.1.toNNReal q.2 * H' q.1.toNNReal q.2) (pm P T) :=
      hHT.integrable_mul hHT'
    have hFni : ∀ n, Integrable (fun q : ℝ × Ω => (Hs n).eval q.1.toNNReal q.2 *
        (Gs n).eval q.1.toNNReal q.2) (pm P T) := fun n =>
      (eval_memLp (Hs n) T).integrable_mul (eval_memLp (Gs n) T)
    have hE1 : ∀ n, MemLp (fun q : ℝ × Ω => (Hs n).eval q.1.toNNReal q.2) 2 (pm P T) :=
      fun n => eval_memLp (Hs n) T
    have hE2 : ∀ n, MemLp (fun q : ℝ × Ω => (Gs n).eval q.1.toNNReal q.2) 2 (pm P T) :=
      fun n => eval_memLp (Gs n) T
    have e1 := (eval_conv_iff hL.1 Hs).1 h1
    have e2 := (eval_conv_iff hL'.1 Gs).1 g1
    have cY := prod_L1 hHT hHT' hE1 hE2 e1 e2
    have cY' : Tendsto (fun n => eLpNorm (fun ω => (∫ r in Set.Ioc (s : ℝ) t,
        (Hs n).eval r.toNNReal ω * (Gs n).eval r.toNNReal ω) -
        ∫ r in Set.Ioc (s : ℝ) t, H r.toNNReal ω * H' r.toNNReal ω) 1 P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds cY (fun _ => zero_le)
        (fun n => ioc_bound (hFni n) hFi ht)
    refine condExp_lim (m := 𝓕 s)
      (X := fun ω => (J t ω - J s ω) * (J' t ω - J' s ω))
      (Y := fun ω => ∫ r in Set.Ioc (s : ℝ) t, H r.toNNReal ω * H' r.toNNReal ω)
      (Xs := fun n ω => ((Hs n).integral (fun s ω => B s ω j) t ω -
        (Hs n).integral (fun s ω => B s ω j) s ω) * ((Gs n).integral (fun s ω => B s ω j') t ω -
        (Gs n).integral (fun s ω => B s ω j') s ω))
      (Ys := fun n ω => ∫ r in Set.Ioc (s : ℝ) t,
        (Hs n).eval r.toNNReal ω * (Gs n).eval r.toNNReal ω)
      hXi (ioc_integrable hFi ht) hXsi (fun n => ioc_integrable (hFni n) ht) cX cY' (fun n => ?_)
    have := simple_condExp_cov hB (Hs n) (Gs n) j j' hst ht
    simp only [if_pos hjj] at this
    exact this
  · simp only [if_neg hjj]
    refine condExp_lim (m := 𝓕 s)
      (X := fun ω => (J t ω - J s ω) * (J' t ω - J' s ω))
      (Y := fun _ => (0 : ℝ))
      (Xs := fun n ω => ((Hs n).integral (fun s ω => B s ω j) t ω -
        (Hs n).integral (fun s ω => B s ω j) s ω) * ((Gs n).integral (fun s ω => B s ω j') t ω -
        (Gs n).integral (fun s ω => B s ω j') s ω))
      (Ys := fun _ _ => (0 : ℝ)) hXi
      (integrable_zero _ _ P) hXsi (fun n => integrable_zero _ _ P) cX
      (Tendsto.congr (fun n => by simp) tendsto_const_nhds) (fun n => ?_)
    have := simple_condExp_cov hB (Hs n) (Gs n) j j' hst ht
    simp only [if_neg hjj] at this
    exact this
end ItoP
end ItoLP
open You2015.Shared
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
section ItoLTransfer
theorem itoL_coord_sum {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ j, f j) i = ∑ j, f j i := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
theorem itoL_enorm_coord_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ‖v i‖ₑ ≤ ‖v‖ₑ :=
  PiLp.enorm_apply_le v i
theorem itoL_enorm_sq_sum {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ₑ ^ 2 = ∑ i, ‖v i‖ₑ ^ 2 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) v
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), h,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
theorem itoL_enorm_sq_real (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x * x) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
theorem itoL_sub_coord {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    a i - b i = (a - b) i := by simp
theorem itoL_coord_cont {n : ℕ} (i : Fin n) :
    Continuous (fun v : EuclideanSpace ℝ (Fin n) => v i) :=
  PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i
variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {n : ℕ}
noncomputable def itoL_cSI {T : ℝ≥0} (G : SimpleIntegrand (EuclideanSpace ℝ (Fin n)) 𝓕 P T)
    (i : Fin n) : ItoLP.PSI 𝓕 P T where
  r := G.p
  t := G.t
  mono := G.mono
  start := G.start
  finish := G.finish
  ξ := fun j ω => G.ξ j ω i
  meas := fun j => (itoL_coord_cont i).comp_stronglyMeasurable (G.meas j)
  sq := fun j => lt_of_le_of_lt
    (lintegral_mono fun ω => pow_le_pow_left' (itoL_enorm_coord_le _ i) 2) (G.sq j)
theorem itoL_cSI_eval {T : ℝ≥0} (G : SimpleIntegrand (EuclideanSpace ℝ (Fin n)) 𝓕 P T)
    (i : Fin n) (s : ℝ≥0) (ω : Ω) : (itoL_cSI G i).eval s ω = G.eval s ω i := by
  show ∑ j : Fin G.p, (if G.t j.castSucc < s ∧ s ≤ G.t j.succ then G.ξ j ω i else 0) = _
  simp only [SimpleIntegrand.eval, itoL_coord_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp
theorem itoL_cSI_integral {T : ℝ≥0} (G : SimpleIntegrand (EuclideanSpace ℝ (Fin n)) 𝓕 P T)
    (i : Fin n) (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    (itoL_cSI G i).integral W u ω = G.integral W u ω i := by
  show ∑ j : Fin G.p, G.ξ j ω i * (W (min (G.t j.succ) u) ω - W (min (G.t j.castSucc) u) ω) = _
  simp only [SimpleIntegrand.integral, itoL_coord_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]
theorem itoL_coord {W : ℝ≥0 → Ω → ℝ} {H J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hJ : IsItoIntegral P 𝓕 W H J) (i : Fin n) (T : ℝ≥0) :
    ItoLP.PIto 𝓕 P T W (fun s ω => H s ω i) (fun t ω => J t ω i) := by
  obtain ⟨hprog, hint, hA, happ⟩ := hJ
  obtain ⟨Hs, h1, h2⟩ := happ T
  refine ⟨⟨fun t => (itoL_coord_cont i).comp_stronglyMeasurable (hprog t),
    lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun s =>
      pow_le_pow_left' (itoL_enorm_coord_le _ i) 2) (hint T)⟩,
    fun t => (itoL_coord_cont i).comp_stronglyMeasurable (hA t),
    fun m => itoL_cSI (Hs m) i, ?_, fun t ht => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      (fun m => lintegral_mono fun ω => lintegral_mono fun s => ?_)
    rw [itoL_cSI_eval, itoL_sub_coord]
    exact pow_le_pow_left' (itoL_enorm_coord_le _ i) 2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 t ht)
      (fun _ => zero_le) (fun m => lintegral_mono fun ω => ?_)
    rw [itoL_cSI_integral, itoL_sub_coord]
    exact pow_le_pow_left' (itoL_enorm_coord_le _ i) 2
end ItoLTransfer
section ItoL
variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {m n : ℕ}
  {w : ℝ≥0 → Ω → Fin m → ℝ}
theorem itoL_coord_memLp (hw : IsFBrownian P 𝓕 w) {k : Fin m}
    {H J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hJ : IsItoIntegral P 𝓕 (fun t ω => w t ω k) H J) (i : Fin n) (t : ℝ≥0) :
    MemLp (fun ω => J t ω i) 2 P :=
  ItoLP.ItoAux.ito_memLp' hw (itoL_coord hJ i t) le_rfl
theorem ito_memLp (hw : IsFBrownian P 𝓕 w) {k : Fin m}
    {H J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hJ : IsItoIntegral P 𝓕 (fun t ω => w t ω k) H J) (t : ℝ≥0) : MemLp (J t) 2 P := by
  have hm : AEStronglyMeasurable (J t) P :=
    ((hJ.2.2.1 t).mono (𝓕.le t)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have e : (fun ω => ‖J t ω‖ ^ 2) = fun ω => ∑ i, ‖J t ω i‖ ^ 2 := by
    funext ω; exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) (J t ω)
  rw [e]
  refine integrable_finset_sum _ fun i _ => ?_
  have hi := itoL_coord_memLp hw hJ i t
  exact (memLp_two_iff_integrable_sq_norm hi.1).1 hi
theorem ito_zero_ae (hw : IsFBrownian P 𝓕 w) {k : Fin m}
    {H J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hJ : IsItoIntegral P 𝓕 (fun t ω => w t ω k) H J) : J 0 =ᵐ[P] 0 := by
  obtain ⟨_, _, hA, happ⟩ := hJ
  obtain ⟨Hs, _, h2⟩ := happ 0
  have h0 := h2 0 le_rfl
  have hz0 : ∀ q, (Hs q).integral (fun t ω => w t ω k) 0 = 0 := by
    intro q; funext ω
    have hmin : ∀ x : ℝ≥0, min x 0 = 0 := fun x => min_eq_right bot_le
    simp [SimpleIntegrand.integral, hmin]
  simp only [hz0, Pi.zero_apply, zero_sub, enorm_neg] at h0
  have hz : ∫⁻ ω, ‖J 0 ω‖ₑ ^ 2 ∂P = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  have hm : AEMeasurable (fun ω => ‖J 0 ω‖ₑ ^ 2) P :=
    ((hA 0).mono (𝓕.le 0)).aestronglyMeasurable.enorm.pow_const 2
  rw [lintegral_eq_zero_iff' hm] at hz
  filter_upwards [hz] with ω hω
  simpa using hω
theorem ito_condExp_incr (hw : IsFBrownian P 𝓕 w) {k : Fin m}
    {H J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hJ : IsItoIntegral P 𝓕 (fun t ω => w t ω k) H J) {s t : ℝ≥0} (hst : s ≤ t) (i : Fin n) :
    P[fun ω => (J t ω - J s ω) i | 𝓕 s] =ᵐ[P] 0 := by
  have e : (fun ω => (J t ω - J s ω) i) = fun ω => J t ω i - J s ω i := by
    funext ω; exact (itoL_sub_coord _ _ i).symm
  rw [e]
  exact ItoLP.ito_condExp_increment hw (itoL_coord hJ i t) hst le_rfl
theorem ito_cov_integrable (hw : IsFBrownian P 𝓕 w) {k k' : Fin m}
    {H J H' J' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hJ : IsItoIntegral P 𝓕 (fun t ω => w t ω k) H J)
    (hJ' : IsItoIntegral P 𝓕 (fun t ω => w t ω k') H' J') (s t : ℝ≥0) (i l : Fin n) :
    Integrable (fun ω => ∫ v in Set.Ioc (s : ℝ) t, H v.toNNReal ω i * H' v.toNNReal ω l) P := by
  have hL := (itoL_coord hJ i t).1
  have hL' := (itoL_coord hJ' l t).1
  exact ItoLP.ItoAux.ioc_integrable
    ((ItoLP.ItoAux.L2F_memLp hL le_rfl).integrable_mul (ItoLP.ItoAux.L2F_memLp hL' le_rfl))
    le_rfl
theorem ito_condExp_cov (hw : IsFBrownian P 𝓕 w) {k k' : Fin m}
    {H J H' J' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hJ : IsItoIntegral P 𝓕 (fun t ω => w t ω k) H J)
    (hJ' : IsItoIntegral P 𝓕 (fun t ω => w t ω k') H' J') {s t : ℝ≥0} (hst : s ≤ t)
    (i l : Fin n) :
    P[fun ω => (J t ω - J s ω) i * (J' t ω - J' s ω) l | 𝓕 s] =ᵐ[P]
      P[fun ω => if k = k' then ∫ v in Set.Ioc (s : ℝ) t, H v.toNNReal ω i * H' v.toNNReal ω l
          else 0 | 𝓕 s] := by
  have e : (fun ω => (J t ω - J s ω) i * (J' t ω - J' s ω) l) =
      fun ω => (J t ω i - J s ω i) * (J' t ω l - J' s ω l) := by
    funext ω; rw [← itoL_sub_coord, ← itoL_sub_coord]
  rw [e]
  exact ItoLP.ito_condExp_cov hw (itoL_coord hJ i t) (itoL_coord hJ' l t) hst le_rfl
theorem itoL_isom_coord (hw : IsFBrownian P 𝓕 w) {k : Fin m}
    {H J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hJ : IsItoIntegral P 𝓕 (fun t ω => w t ω k) H J) {s t : ℝ≥0} (hst : s ≤ t) (i : Fin n) :
    ∫⁻ ω, ‖(J t ω - J s ω) i‖ₑ ^ 2 ∂P =
      ∫⁻ q, ‖H q.1.toNNReal q.2 i‖ₑ ^ 2 ∂((volume.restrict (Set.Ioc (s : ℝ) t)).prod P) := by
  set μ' := (volume.restrict (Set.Ioc (s : ℝ) t)).prod P with hμ'
  have hle : μ' ≤ ItoLP.ItoAux.pm P t :=
    Measure.prod_mono (Measure.restrict_mono (ItoLP.ItoAux.ioc_sub le_rfl) le_rfl) le_rfl
  have hL := (itoL_coord hJ i t).1
  have hHt := ItoLP.ItoAux.L2F_memLp hL le_rfl
  have hFi : Integrable (fun q : ℝ × Ω => H q.1.toNNReal q.2 i * H q.1.toNNReal q.2 i) μ' :=
    (hHt.integrable_mul hHt).mono_measure hle
  have hJt := itoL_coord_memLp hw hJ i t
  have hJs := itoL_coord_memLp hw hJ i s
  have hD := hJt.sub hJs
  have hDi : Integrable (fun ω => (J t ω i - J s ω i) * (J t ω i - J s ω i)) P :=
    hD.integrable_mul hD
  have hc := ito_condExp_cov hw hJ hJ hst i i
  simp only [if_true] at hc
  have hE : ∫ ω, (J t ω i - J s ω i) * (J t ω i - J s ω i) ∂P =
      ∫ ω, (∫ v in Set.Ioc (s : ℝ) t, H v.toNNReal ω i * H v.toNNReal ω i) ∂P := by
    have e1 := integral_condExp (μ := P) (𝓕.le s)
      (f := fun ω => (J t ω - J s ω) i * (J t ω - J s ω) i)
    have e2 := integral_condExp (μ := P) (𝓕.le s)
      (f := fun ω => ∫ v in Set.Ioc (s : ℝ) t, H v.toNNReal ω i * H v.toNNReal ω i)
    have e3 := integral_congr_ae hc
    simp only [← itoL_sub_coord] at e1 e3
    rw [← e1, e3, e2]
  have hL1 : ∫⁻ ω, ‖(J t ω - J s ω) i‖ₑ ^ 2 ∂P =
      ENNReal.ofReal (∫ ω, (J t ω i - J s ω i) * (J t ω i - J s ω i) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hDi (ae_of_all _ fun ω => mul_self_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [← itoL_sub_coord, itoL_enorm_sq_real]
  have hR1 : ∫⁻ q, ‖H q.1.toNNReal q.2 i‖ₑ ^ 2 ∂μ' =
      ENNReal.ofReal (∫ q, H q.1.toNNReal q.2 i * H q.1.toNNReal q.2 i ∂μ') := by
    rw [ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ fun q => mul_self_nonneg _)]
    refine lintegral_congr fun q => ?_
    rw [itoL_enorm_sq_real]
  rw [hL1, hR1, hE, integral_prod_symm _ hFi]
theorem ito_isometry_lint (hw : IsFBrownian P 𝓕 w) {k : Fin m}
    {H J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hJ : IsItoIntegral P 𝓕 (fun t ω => w t ω k) H J) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫⁻ ω, ‖J t ω - J s ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ∫⁻ v in Set.Ioc (s : ℝ) t, ‖H v.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
  set μ' := (volume.restrict (Set.Ioc (s : ℝ) t)).prod P with hμ'
  have hle : μ' ≤ ItoLP.ItoAux.pm P t :=
    Measure.prod_mono (Measure.restrict_mono (ItoLP.ItoAux.ioc_sub le_rfl) le_rfl) le_rfl
  have hHm : AEStronglyMeasurable (fun q : ℝ × Ω => H q.1.toNNReal q.2) μ' :=
    (ItoLP.ItoAux.prog_aesm hJ.1 t).mono_measure hle
  have hRprod : ∫⁻ ω, ∫⁻ v in Set.Ioc (s : ℝ) t, ‖H v.toNNReal ω‖ₑ ^ 2 ∂volume ∂P =
      ∫⁻ q, ‖H q.1.toNNReal q.2‖ₑ ^ 2 ∂μ' :=
    (lintegral_prod_symm (fun q : ℝ × Ω => ‖H q.1.toNNReal q.2‖ₑ ^ 2)
      (hHm.enorm.pow_const 2)).symm
  rw [hRprod]
  simp_rw [itoL_enorm_sq_sum]
  have hJm : ∀ u, AEStronglyMeasurable (J u) P := fun u =>
    ((hJ.2.2.1 u).mono (𝓕.le u)).aestronglyMeasurable
  have hLsum : ∫⁻ ω, ∑ i, ‖(J t ω - J s ω) i‖ₑ ^ 2 ∂P =
      ∑ i, ∫⁻ ω, ‖(J t ω - J s ω) i‖ₑ ^ 2 ∂P :=
    lintegral_finset_sum' _ fun i _ =>
      ((itoL_coord_cont i).comp_aestronglyMeasurable ((hJm t).sub (hJm s))).enorm.pow_const 2
  have hRsum : ∫⁻ q, ∑ i, ‖H q.1.toNNReal q.2 i‖ₑ ^ 2 ∂μ' =
      ∑ i, ∫⁻ q, ‖H q.1.toNNReal q.2 i‖ₑ ^ 2 ∂μ' :=
    lintegral_finset_sum' _ fun i _ =>
      ((itoL_coord_cont i).comp_aestronglyMeasurable hHm).enorm.pow_const 2
  rw [hLsum, hRsum]
  exact Finset.sum_congr rfl fun i _ => itoL_isom_coord hw hJ hst i
end ItoL
end You2015.Asymp.Lib


