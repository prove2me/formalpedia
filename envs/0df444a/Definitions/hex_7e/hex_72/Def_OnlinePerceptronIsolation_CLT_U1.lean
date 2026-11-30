-- Prove2me | Definitions.hex_7e.hex_72.Def_OnlinePerceptronIsolation_CLT_U1
-- name    : OnlinePerceptronIsolation_CLT_U1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:49:07.932182+00:00
-- url     : https://prove2.me/theorems/7e72df24-a425-4cf5-9636-663ddf947f90
-- title:
--   Orthant CLT library, unit 1 (Gaussian calculus, product lemma, Nazarov, Bernstein)
-- statement:
--   Library unit 1 of a formal proof of a high-dimensional central limit theorem for lower orthants (a variant of the Chernozhukov–Chetverikov–Koike nearly optimal CLT), used for the shell bound in Lemma 4.2 of Li–Schoenbach.
--
--   It defines the Gaussian-smoothed orthant indicator $F_\varepsilon(x)=\prod_{j}\Phi\big((u_j-x_j)/\varepsilon\big)$, the derivatives $L_k=(\log\Phi)^{(k)}$ of the log standard normal distribution function, and the product quantities $Q_2,Q_4$, and proves:
--
--   1. one-dimensional Gaussian facts (Mills-ratio bounds, $|L_k(x)|\le 1000(1+|x|)^k$ and window majorants);
--   2. the product lemma $\prod_j\Phi(z_j)\sum_j|L_1(z_j)|\le C\sqrt{\log d}$ and its second- and fourth-order analogues $Q_2\le C\log d$, $Q_4\le C(\log d)^2$;
--   3. Nazarov-type strip bounds for Gaussian vectors with an identity covariance component;
--   4. a Bernstein maximal inequality $\mathbb E\max_k|\sum_i Y_{ik}|\le C(\sqrt{v\log 2N}+c\log 2N)$ and the smoothing inequality of CCK23 Lemma 11.2.
--
--   **Formalization Note** All declarations live in namespace `OPI`; the unit is sorry-free and is imported by the later units.
-- source:
--   Li–Schoenbach, Online Algorithms Cannot Find Isolated Perceptron Solutions (STOC'27 #485), proof of Lemma 4.2 (CLT step, Appendix A); Chernozhukov–Chetverikov–Koike 2023, Nearly optimal central limit theorem and bootstrap approximations in high dimensions, Ann. Appl. Probab., arXiv:2012.09513, Theorem 2.1 and Lemmas 6.2, 11.2

import Mathlib
import Definitions.hex_c7.hex_9b.Def_OnlinePerceptronIsolation_Binary_Uniqueness
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
namespace OPI
noncomputable def stdG (k : ℕ) : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => gaussianReal 0 1
noncomputable def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x
noncomputable def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x
noncomputable def lam (x : ℝ) : ℝ := phi x / Phi x
noncomputable def L1 (x : ℝ) : ℝ := lam x
noncomputable def L2 (x : ℝ) : ℝ := -(lam x * (x + lam x))
noncomputable def L3 (x : ℝ) : ℝ :=
  lam x * (x + lam x) ^ 2 + lam x ^ 2 * (x + lam x) - lam x
noncomputable def L4 (x : ℝ) : ℝ :=
  -(lam x * (x + lam x) ^ 3) + 3 * lam x * (x + lam x) - 4 * lam x ^ 2 * (x + lam x) ^ 2
    + lam x ^ 2 - lam x ^ 3 * (x + lam x)
noncomputable def prodPhi {d : ℕ} (z : Fin d → ℝ) : ℝ := ∏ j, Phi (z j)
noncomputable def aSum {d : ℕ} (L : ℝ → ℝ) (z : Fin d → ℝ) : ℝ := ∑ j, |L (z j)|
noncomputable def Lmaj (k : ℕ) (η x : ℝ) : ℝ :=
  if η ≤ x then 1000 * (1 + x + η) ^ (k - 1) * phi (x - η) else 1000 * (1 + |x| + η) ^ k
noncomputable def aMaj {d : ℕ} (k : ℕ) (η : ℝ) (z : Fin d → ℝ) : ℝ := ∑ j, Lmaj k η (z j)
noncomputable def Q2 {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  prodPhi z * (aSum L1 z ^ 2 + aSum L2 z)
noncomputable def poly4 {d : ℕ} (c ℓ1 ℓ2 ℓ3 ℓ4 : Fin d → ℝ) : ℝ :=
  (∑ j, c j ^ 4 * ℓ4 j) + 4 * (∑ j, |c j| ^ 3 * ℓ3 j) * (∑ j, |c j| * ℓ1 j)
    + 3 * (∑ j, c j ^ 2 * ℓ2 j) ^ 2 + 6 * (∑ j, c j ^ 2 * ℓ2 j) * (∑ j, |c j| * ℓ1 j) ^ 2
    + (∑ j, |c j| * ℓ1 j) ^ 4
noncomputable def Q4 {d : ℕ} (η : ℝ) (z : Fin d → ℝ) : ℝ :=
  prodPhi (fun j => z j + η) *
    (aMaj 1 η z ^ 4 + 6 * aMaj 1 η z ^ 2 * aMaj 2 η z + 3 * aMaj 2 η z ^ 2
      + 4 * aMaj 1 η z * aMaj 3 η z + aMaj 4 η z)
noncomputable def zv {d : ℕ} (ε : ℝ) (u x : Fin d → ℝ) : Fin d → ℝ := fun j => (u j - x j) / ε
noncomputable def orthF {d : ℕ} (ε : ℝ) (u x : Fin d → ℝ) : ℝ := prodPhi (zv ε u x)
noncomputable def gradF {d : ℕ} (ε : ℝ) (u x : Fin d → ℝ) (j : Fin d) : ℝ :=
  -(orthF ε u x * L1 (zv ε u x j)) / ε
noncomputable def hessF {d : ℕ} (ε : ℝ) (u x : Fin d → ℝ) (j k : Fin d) : ℝ :=
  orthF ε u x * (L1 (zv ε u x j) * L1 (zv ε u x k) + if j = k then L2 (zv ε u x j) else 0) / ε ^ 2
noncomputable def sumW {d n : ℕ} (X : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  fun j => (∑ i, X i j) / Real.sqrt n
noncomputable def iidLaw {d : ℕ} (n : ℕ) (μ : Measure (Fin d → ℝ)) : Measure (Fin n → Fin d → ℝ) :=
  Measure.pi fun _ : Fin n => μ
noncomputable def gaussOrth {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) : ℝ :=
  ((stdG d).prod (stdG d)).real {p | ∀ j, Real.sqrt b * p.1 j + (A.mulVec p.2) j ≤ u j}
noncomputable def tcov {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  b • (1 : Matrix (Fin d) (Fin d) ℝ) + A * A.transpose
end OPI
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
namespace OPI
theorem phi_eq (x : ℝ) : phi x = Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
  unfold phi
  rw [gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  ring
theorem phi_pos (x : ℝ) : 0 < phi x := by
  rw [phi_eq]; positivity
lemma G1_sqrt2pi_ge : 2 ≤ Real.sqrt (2 * Real.pi) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  calc (2:ℝ) = Real.sqrt 4 := h4.symm
    _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
lemma G1_sqrt2pi_le : Real.sqrt (2 * Real.pi) ≤ 4 := by
  have h4 : Real.sqrt 16 = 4 := by
    rw [show (16:ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  calc Real.sqrt (2 * Real.pi) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_four])
    _ = 4 := h4
theorem phi_le (x : ℝ) : phi x ≤ 1 / 2 := by
  rw [phi_eq, div_le_div_iff₀ (by linarith [G1_sqrt2pi_ge]) (by norm_num)]
  have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
  nlinarith [G1_sqrt2pi_ge]
lemma G1_phi_zero_ge : 1 / 4 ≤ phi 0 := by
  rw [phi_eq]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero]
  rw [div_le_div_iff₀ (by norm_num) (by linarith [G1_sqrt2pi_ge])]
  linarith [G1_sqrt2pi_le]
lemma G1_phi_neg (x : ℝ) : phi (-x) = phi x := by
  rw [phi_eq, phi_eq, neg_sq]
lemma G1_hd_gauss (x : ℝ) : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
  exact ((hasDerivAt_pow 2 x).fun_neg.div_const 2).congr_deriv (by push_cast; ring)
theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have hf : phi = fun y => Real.exp (-y ^ 2 / 2) / Real.sqrt (2 * Real.pi) := funext phi_eq
  have h := ((G1_hd_gauss x).exp).div_const (Real.sqrt (2 * Real.pi))
  have h2 : HasDerivAt (fun y => Real.exp (-y ^ 2 / 2) / Real.sqrt (2 * Real.pi)) (-x * phi x) x :=
    h.congr_deriv (by rw [phi_eq]; ring)
  rwa [← hf] at h2
lemma G1_continuous_phi : Continuous phi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_phi x).continuousAt
lemma G1_phi_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : phi b ≤ phi a := by
  rw [phi_eq, phi_eq]
  gcongr
lemma G1_Phi_eq_integral (y : ℝ) : Phi y = ∫ t in Set.Iic y, phi t := by
  unfold Phi phi
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Iic (fun t _ => gaussianPDFReal_nonneg _ _ _)
lemma G1_Phi_sub (a y : ℝ) : Phi y - Phi a = ∫ t in a..y, phi t := by
  rw [G1_Phi_eq_integral, G1_Phi_eq_integral]
  exact intervalIntegral.integral_Iic_sub_Iic (integrable_gaussianPDFReal 0 1).integrableOn
    (integrable_gaussianPDFReal 0 1).integrableOn
theorem hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have h : Phi = fun y => Phi 0 + ∫ t in (0:ℝ)..y, phi t := by
    funext y; rw [← G1_Phi_sub 0 y]; ring
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (G1_continuous_phi.intervalIntegrable _ _)
    G1_continuous_phi.aestronglyMeasurable.stronglyMeasurableAtFilter
    G1_continuous_phi.continuousAt).const_add _
theorem continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Phi x).continuousAt
lemma G1_Phi_strictMono : StrictMono Phi :=
  strictMono_of_hasDerivAt_pos hasDerivAt_Phi phi_pos
theorem Phi_pos (x : ℝ) : 0 < Phi x :=
  lt_of_le_of_lt (cdf_nonneg _ _) (G1_Phi_strictMono (by linarith : x - 1 < x))
theorem Phi_lt_one (x : ℝ) : Phi x < 1 :=
  lt_of_lt_of_le (G1_Phi_strictMono (by linarith : x < x + 1)) (cdf_le_one _ _)
theorem Phi_mono : Monotone Phi := monotone_cdf _
lemma G1_Phi_atTop : Tendsto Phi atTop (𝓝 1) := tendsto_cdf_atTop _
lemma G1_Phi_atBot : Tendsto Phi atBot (𝓝 0) := tendsto_cdf_atBot _
theorem Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  set g : ℝ → ℝ := fun y => Phi (-y) + Phi y with hg
  have hd : ∀ y, HasDerivAt g (phi (-y) * (-1) + phi y) y := fun y =>
    ((hasDerivAt_Phi (-y)).comp y (hasDerivAt_neg y)).add (hasDerivAt_Phi y)
  have hconst : ∀ y z, g y = g z := by
    apply is_const_of_deriv_eq_zero
    · exact fun y => (hd y).differentiableAt
    · intro y; rw [(hd y).deriv, G1_phi_neg]; ring
  have hlim : Tendsto g atTop (𝓝 (0 + 1)) :=
    (G1_Phi_atBot.comp tendsto_neg_atTop_atBot).add G1_Phi_atTop
  have hc : g = fun _ => g x := funext fun y => hconst y x
  rw [hc] at hlim
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  simp only [hg] at this
  linarith
theorem Phi_zero : Phi 0 = 1 / 2 := by
  have := Phi_neg 0
  rw [neg_zero] at this
  linarith
theorem gaussianReal_Iic (x : ℝ) : (gaussianReal 0 1).real (Set.Iic x) = Phi x := by
  unfold Phi; rw [cdf_eq_real]
lemma G1_nonneg_of_deriv_nonpos {g g' : ℝ → ℝ} {a : ℝ} (hd : ∀ x, HasDerivAt g (g' x) x)
    (hneg : ∀ x, a ≤ x → g' x ≤ 0) (hlim : Tendsto g atTop (𝓝 0)) :
    ∀ x, a ≤ x → 0 ≤ g x := by
  intro x hx
  have hanti : AntitoneOn g (Set.Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y).deriv]
      exact hneg y (interior_subset hy)
  apply le_of_tendsto hlim
  rw [eventually_atTop]
  exact ⟨x, fun y hy => hanti hx (le_trans hx hy) hy⟩
lemma G1_nonneg_of_deriv_nonneg {g g' : ℝ → ℝ} {a b : ℝ} (hd : ∀ x, HasDerivAt g (g' x) x)
    (hpos : ∀ x, a ≤ x → x ≤ b → 0 ≤ g' x) (ha : 0 ≤ g a) :
    ∀ x, a ≤ x → x ≤ b → 0 ≤ g x := by
  intro x hx hxb
  have hmono : MonotoneOn g (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y).deriv]
      have := interior_subset hy
      exact hpos y this.1 this.2
  exact ha.trans (hmono ⟨le_rfl, hx.trans hxb⟩ ⟨hx, hxb⟩ hx)
lemma G1_tendsto_gauss (n : ℕ) :
    Tendsto (fun t : ℝ => t ^ n * Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (Real.exp (1 / 2))
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop 0] with t ht; positivity
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have : Real.exp (-t ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-t) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (t - 1)]
    calc t ^ n * Real.exp (-t ^ 2 / 2) ≤ t ^ n * (Real.exp (1 / 2) * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
lemma G1_phi_tendsto : Tendsto phi atTop (𝓝 0) := by
  have h := (G1_tendsto_gauss 0).div_const (Real.sqrt (2 * Real.pi))
  rw [zero_div] at h
  refine h.congr fun t => ?_
  rw [phi_eq, pow_zero, one_mul]
lemma G1_tail_tendsto : Tendsto (fun t => 1 - Phi t) atTop (𝓝 0) := by
  have := (tendsto_const_nhds (x := (1:ℝ))).sub G1_Phi_atTop
  rwa [sub_self] at this
theorem one_sub_Phi_le (x : ℝ) (hx : 0 ≤ x) : 1 - Phi x ≤ Real.exp (-x ^ 2 / 2) / 2 := by
  set c : ℝ := 1 / Real.sqrt (2 * Real.pi) with hc
  have hc0 : 0 < c := by rw [hc]; have := G1_sqrt2pi_ge; positivity
  set g : ℝ → ℝ := fun y => Real.exp (-y ^ 2 / 2) / 2 - (1 - Phi y) with hg
  have hd : ∀ y, HasDerivAt g (Real.exp (-y ^ 2 / 2) * (c - y / 2)) y := by
    intro y
    have h1 := ((G1_hd_gauss y).exp).div_const 2
    have h2 := (hasDerivAt_Phi y).const_sub 1
    exact (h1.fun_sub h2).congr_deriv (by rw [phi_eq, hc]; ring)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 := (G1_tendsto_gauss 0).div_const 2
    have := h1.sub G1_tail_tendsto
    rw [zero_div, sub_zero] at this
    refine this.congr fun t => ?_
    simp only [hg, pow_zero, one_mul]
  have key : 0 ≤ g x := by
    rcases le_total x (2 * c) with h | h
    · refine G1_nonneg_of_deriv_nonneg hd (fun y _ hy => ?_) ?_ x hx h
      · apply mul_nonneg (Real.exp_pos _).le; linarith
      · simp only [hg]; rw [Phi_zero]; norm_num
    · refine G1_nonneg_of_deriv_nonpos hd (fun y hy => ?_) hlim x h
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le; linarith
  simp only [hg] at key
  linarith
theorem Phi_le_of_nonpos (x : ℝ) (hx : x ≤ 0) : Phi x ≤ Real.exp (-x ^ 2 / 2) / 2 := by
  have h := one_sub_Phi_le (-x) (by linarith)
  rw [Phi_neg, neg_sq] at h
  linarith
lemma G1_tail_le_two_phi (t : ℝ) (ht : 0 ≤ t) : 1 - Phi t ≤ 2 * phi t := by
  set k : ℝ → ℝ := fun y => 2 * phi y - (1 - Phi y) with hk
  have hd : ∀ y, HasDerivAt k (phi y * (1 - 2 * y)) y := by
    intro y
    exact (((hasDerivAt_phi y).const_mul 2).fun_sub ((hasDerivAt_Phi y).const_sub 1)).congr_deriv
      (by ring)
  have hlim : Tendsto k atTop (𝓝 0) := by
    have := (G1_phi_tendsto.const_mul 2).sub G1_tail_tendsto
    rwa [mul_zero, sub_zero] at this
  have key : 0 ≤ k t := by
    rcases le_total t (1 / 2) with h | h
    · refine G1_nonneg_of_deriv_nonneg hd (fun y _ hy => ?_) ?_ t ht h
      · apply mul_nonneg (phi_pos y).le; linarith
      · simp only [hk]; rw [Phi_zero]; linarith [G1_phi_zero_ge]
    · refine G1_nonneg_of_deriv_nonpos hd (fun y hy => ?_) hlim t h
      apply mul_nonpos_of_nonneg_of_nonpos (phi_pos y).le; linarith
  simp only [hk] at key
  linarith
lemma G1_hazard (t : ℝ) (ht : 0 ≤ t) : phi t ≤ (t + 2) * (1 - Phi t) := by
  set g : ℝ → ℝ := fun y => (y + 2) * (1 - Phi y) - phi y with hg
  have hd : ∀ y, HasDerivAt g ((1 - Phi y) - 2 * phi y) y := by
    intro y
    exact ((((hasDerivAt_id' y).add_const 2).fun_mul ((hasDerivAt_Phi y).const_sub 1)).fun_sub
      (hasDerivAt_phi y)).congr_deriv (by ring)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hA : Tendsto (fun y => (y + 2) * (1 - Phi y)) atTop (𝓝 0) := by
      have hb := ((G1_tendsto_gauss 1).add ((G1_tendsto_gauss 0).const_mul 2)).div_const 2
      rw [mul_zero, add_zero, zero_div] at hb
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      · filter_upwards [eventually_ge_atTop 0] with y hy
        exact mul_nonneg (by linarith) (by linarith [Phi_lt_one y])
      · filter_upwards [eventually_ge_atTop 0] with y hy
        have := one_sub_Phi_le y hy
        calc (y + 2) * (1 - Phi y) ≤ (y + 2) * (Real.exp (-y ^ 2 / 2) / 2) :=
              mul_le_mul_of_nonneg_left this (by linarith)
          _ = _ := by ring
    have := hA.sub G1_phi_tendsto
    rwa [sub_zero] at this
  have key := G1_nonneg_of_deriv_nonpos hd
    (fun y hy => by linarith [G1_tail_le_two_phi y hy]) hlim t ht
  simp only [hg] at key
  linarith
theorem phi_le_tail (x : ℝ) (hx : 0 ≤ x) : phi x ≤ 2 * (1 + x) * (1 - Phi x) := by
  have h := G1_hazard x hx
  have h1 : 0 ≤ 1 - Phi x := by linarith [Phi_lt_one x]
  nlinarith
theorem lam_pos (x : ℝ) : 0 < lam x := div_pos (phi_pos x) (Phi_pos x)
lemma G1_Phi_ge_half (x : ℝ) (hx : 0 ≤ x) : 1 / 2 ≤ Phi x := by
  rw [← Phi_zero]; exact Phi_mono hx
lemma G1_lam_le_two_phi (x : ℝ) (hx : 0 ≤ x) : lam x ≤ 2 * phi x := by
  unfold lam
  rw [div_le_iff₀ (Phi_pos x)]
  have := G1_Phi_ge_half x hx
  nlinarith [phi_pos x]
theorem lam_le (x : ℝ) : lam x ≤ |x| + 2 := by
  rcases le_total 0 x with hx | hx
  · have := G1_lam_le_two_phi x hx
    have := phi_le x
    have := abs_nonneg x
    linarith
  · have ht : 0 ≤ -x := by linarith
    have h := G1_hazard (-x) ht
    have hP : Phi x = 1 - Phi (-x) := by rw [Phi_neg]; ring
    unfold lam
    rw [← G1_phi_neg x, hP, div_le_iff₀ (by linarith [Phi_lt_one (-x)]), abs_of_nonpos hx]
    exact h
theorem hasDerivAt_logPhi (x : ℝ) : HasDerivAt (fun y => Real.log (Phi y)) (L1 x) x :=
  (hasDerivAt_Phi x).log (Phi_pos x).ne'
lemma G1_hasDerivAt_lam (x : ℝ) : HasDerivAt lam (L2 x) x := by
  have h := (hasDerivAt_phi x).fun_div (hasDerivAt_Phi x) (Phi_pos x).ne'
  refine h.congr_deriv ?_
  unfold L2 lam
  have := (Phi_pos x).ne'
  field_simp
  ring
theorem hasDerivAt_L1 (x : ℝ) : HasDerivAt L1 (L2 x) x := G1_hasDerivAt_lam x
theorem hasDerivAt_L2 (x : ℝ) : HasDerivAt L2 (L3 x) x := by
  have hl := G1_hasDerivAt_lam x
  have hq := (hasDerivAt_id' x).fun_add hl
  refine (hl.fun_mul hq).fun_neg.congr_deriv ?_
  unfold L2 L3; ring
theorem hasDerivAt_L3 (x : ℝ) : HasDerivAt L3 (L4 x) x := by
  have hl := G1_hasDerivAt_lam x
  have hq := (hasDerivAt_id' x).fun_add hl
  refine (((hl.fun_mul (hq.fun_pow 2)).fun_add ((hl.fun_pow 2).fun_mul hq)).fun_sub hl).congr_deriv ?_
  rw [show (2:ℕ) - 1 = 1 from rfl]
  unfold L2 L4; push_cast; ring
lemma G1_continuous_lam : Continuous lam :=
  continuous_iff_continuousAt.2 fun x => (G1_hasDerivAt_lam x).continuousAt
theorem continuous_L (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 4) :
    Continuous (fun x => ([L1, L2, L3, L4].getD (k - 1) L1) x) := by
  obtain ⟨h1, h4⟩ := hk
  have hl := G1_continuous_lam
  interval_cases k
  · exact continuous_iff_continuousAt.2 fun x => (hasDerivAt_L1 x).continuousAt
  · exact continuous_iff_continuousAt.2 fun x => (hasDerivAt_L2 x).continuousAt
  · exact continuous_iff_continuousAt.2 fun x => (hasDerivAt_L3 x).continuousAt
  · show Continuous L4
    unfold L4
    fun_prop
lemma G1_abs5 (a b c d e : ℝ) : |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  calc |a + b + c + d + e| ≤ |a + b + c + d| + |e| := abs_add_le _ _
    _ ≤ |a + b + c| + |d| + |e| := by gcongr; exact abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| + |e| := by gcongr; exact abs_add_le _ _
    _ ≤ |a| + |b| + |c| + |d| + |e| := by gcongr; exact abs_add_le _ _
lemma G1_abs3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  calc |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
    _ ≤ |a| + |b| + |c| := by gcongr; exact abs_add_le _ _
lemma G1_L_abs (x : ℝ) :
    |L1 x| = lam x ∧ |L2 x| = lam x * |x + lam x| ∧
    |L3 x| ≤ lam x * |x + lam x| ^ 2 + lam x ^ 2 * |x + lam x| + lam x ∧
    |L4 x| ≤ lam x * |x + lam x| ^ 3 + 3 * lam x * |x + lam x| + 4 * lam x ^ 2 * |x + lam x| ^ 2
      + lam x ^ 2 + lam x ^ 3 * |x + lam x| := by
  have hl := lam_pos x
  refine ⟨abs_of_pos hl, ?_, ?_, ?_⟩
  · unfold L2; rw [abs_neg, abs_mul, abs_of_pos hl]
  · have e : L3 x = lam x * (x + lam x) ^ 2 + lam x ^ 2 * (x + lam x) + -lam x := by
      unfold L3; ring
    rw [e]
    refine (G1_abs3 _ _ _).trans (le_of_eq ?_)
    simp only [abs_neg, abs_mul, abs_pow, abs_of_pos hl]
  · have e : L4 x = -(lam x * (x + lam x) ^ 3) + 3 * lam x * (x + lam x)
        + -(4 * lam x ^ 2 * (x + lam x) ^ 2) + lam x ^ 2 + -(lam x ^ 3 * (x + lam x)) := by
      unfold L4; ring
    rw [e]
    refine (G1_abs5 _ _ _ _ _).trans (le_of_eq ?_)
    simp only [abs_neg, abs_mul, abs_pow, abs_of_pos hl, abs_of_pos (by norm_num : (0:ℝ) < 3),
      abs_of_pos (by norm_num : (0:ℝ) < 4)]
lemma G1_glob (x : ℝ) : 0 < lam x ∧ lam x ≤ 2 * (1 + |x|) ∧ |x + lam x| ≤ 2 * (1 + |x|) := by
  have h1 := lam_pos x
  have h2 := lam_le x
  have h3 := abs_add_le x (lam x)
  rw [abs_of_pos h1] at h3
  refine ⟨h1, by linarith [abs_nonneg x], by linarith⟩
theorem abs_L1_le (x : ℝ) : |L1 x| ≤ 1000 * (1 + |x|) := by
  obtain ⟨h0, hl, hq⟩ := G1_glob x
  rw [(G1_L_abs x).1]; linarith [abs_nonneg x]
theorem abs_L2_le (x : ℝ) : |L2 x| ≤ 1000 * (1 + |x|) ^ 2 := by
  obtain ⟨h0, hl, hq⟩ := G1_glob x
  rw [(G1_L_abs x).2.1]
  have ha : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
  calc lam x * |x + lam x| ≤ (2 * (1 + |x|)) * (2 * (1 + |x|)) := by gcongr
    _ ≤ _ := by nlinarith
theorem abs_L3_le (x : ℝ) : |L3 x| ≤ 1000 * (1 + |x|) ^ 3 := by
  obtain ⟨h0, hl, hq⟩ := G1_glob x
  refine (G1_L_abs x).2.2.1.trans ?_
  set a := 1 + |x|
  have ha : 1 ≤ a := by linarith [abs_nonneg x]
  calc lam x * |x + lam x| ^ 2 + lam x ^ 2 * |x + lam x| + lam x
      ≤ (2 * a) * (2 * a) ^ 2 + (2 * a) ^ 2 * (2 * a) + 2 * a := by gcongr
    _ ≤ _ := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1) ha 2]
theorem abs_L4_le (x : ℝ) : |L4 x| ≤ 1000 * (1 + |x|) ^ 4 := by
  obtain ⟨h0, hl, hq⟩ := G1_glob x
  refine (G1_L_abs x).2.2.2.trans ?_
  set a := 1 + |x|
  have ha : 1 ≤ a := by linarith [abs_nonneg x]
  calc lam x * |x + lam x| ^ 3 + 3 * lam x * |x + lam x| + 4 * lam x ^ 2 * |x + lam x| ^ 2
      + lam x ^ 2 + lam x ^ 3 * |x + lam x|
      ≤ (2 * a) * (2 * a) ^ 3 + 3 * (2 * a) * (2 * a) + 4 * (2 * a) ^ 2 * (2 * a) ^ 2
        + (2 * a) ^ 2 + (2 * a) ^ 3 * (2 * a) := by gcongr
    _ ≤ _ := by
      have h2 : a ^ 2 ≤ a ^ 4 := pow_le_pow_right₀ ha (by norm_num)
      nlinarith
lemma G1_pos (x : ℝ) (hx : 0 ≤ x) :
    0 < lam x ∧ lam x ≤ 2 * phi x ∧ lam x ≤ 1 ∧ |x + lam x| ≤ 1 + x := by
  have h1 := lam_pos x
  have h2 := G1_lam_le_two_phi x hx
  have h3 := phi_le x
  refine ⟨h1, h2, by linarith, ?_⟩
  rw [abs_of_pos (by linarith)]; linarith
theorem abs_L1_le_pos (x : ℝ) (hx : 0 ≤ x) : |L1 x| ≤ 1000 * phi x := by
  obtain ⟨h0, h2p, h1, hq⟩ := G1_pos x hx
  rw [(G1_L_abs x).1]; linarith [phi_pos x]
theorem abs_L2_le_pos (x : ℝ) (hx : 0 ≤ x) : |L2 x| ≤ 1000 * (1 + x) * phi x := by
  obtain ⟨h0, h2p, h1, hq⟩ := G1_pos x hx
  rw [(G1_L_abs x).2.1]
  have hp := phi_pos x
  calc lam x * |x + lam x| ≤ (2 * phi x) * (1 + x) := by gcongr
    _ ≤ _ := by nlinarith
theorem abs_L3_le_pos (x : ℝ) (hx : 0 ≤ x) : |L3 x| ≤ 1000 * (1 + x) ^ 2 * phi x := by
  obtain ⟨h0, h2p, h1, hq⟩ := G1_pos x hx
  refine (G1_L_abs x).2.2.1.trans ?_
  have hp := phi_pos x
  set Q := |x + lam x|
  have hQ : 0 ≤ Q := abs_nonneg _
  have e2 : lam x ^ 2 ≤ lam x := by nlinarith
  have hb : 1 ≤ 1 + x := by linarith
  calc lam x * Q ^ 2 + lam x ^ 2 * Q + lam x ≤ lam x * Q ^ 2 + lam x * Q + lam x := by gcongr
    _ = lam x * (Q ^ 2 + Q + 1) := by ring
    _ ≤ (2 * phi x) * ((1 + x) ^ 2 + (1 + x) + 1) := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hb hp.le]
theorem abs_L4_le_pos (x : ℝ) (hx : 0 ≤ x) : |L4 x| ≤ 1000 * (1 + x) ^ 3 * phi x := by
  obtain ⟨h0, h2p, h1, hq⟩ := G1_pos x hx
  refine (G1_L_abs x).2.2.2.trans ?_
  have hp := phi_pos x
  set Q := |x + lam x|
  have hQ : 0 ≤ Q := abs_nonneg _
  have e2 : lam x ^ 2 ≤ lam x := by nlinarith
  have e3 : lam x ^ 3 ≤ lam x := by nlinarith
  set b := 1 + x
  have hb : 1 ≤ b := by linarith
  calc lam x * Q ^ 3 + 3 * lam x * Q + 4 * lam x ^ 2 * Q ^ 2 + lam x ^ 2 + lam x ^ 3 * Q
      ≤ lam x * Q ^ 3 + 3 * lam x * Q + 4 * lam x * Q ^ 2 + lam x + lam x * Q := by gcongr
    _ = lam x * (Q ^ 3 + 4 * Q + 4 * Q ^ 2 + 1) := by ring
    _ ≤ (2 * phi x) * (b ^ 3 + 4 * b + 4 * b ^ 2 + 1) := by gcongr
    _ ≤ _ := by
      have h1b : b ≤ b ^ 3 := by
        calc b = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ 3 := pow_le_pow_right₀ hb (by norm_num)
      have h2b : b ^ 2 ≤ b ^ 3 := pow_le_pow_right₀ hb (by norm_num)
      have h3b : 1 ≤ b ^ 3 := one_le_pow₀ hb
      nlinarith [mul_le_mul_of_nonneg_left h1b hp.le, mul_le_mul_of_nonneg_left h2b hp.le,
        mul_le_mul_of_nonneg_left h3b hp.le]
lemma G1_Lmaj_gen (k : ℕ) (L : ℝ → ℝ) (hglob : ∀ x, |L x| ≤ 1000 * (1 + |x|) ^ k)
    (hpos : ∀ x, 0 ≤ x → |L x| ≤ 1000 * (1 + x) ^ (k - 1) * phi x)
    (η x t : ℝ) (hη : 0 ≤ η) (ht : |t| ≤ η) : |L (x + t)| ≤ Lmaj k η x := by
  have ht' := abs_le.mp ht
  unfold Lmaj
  split_ifs with h
  · have hy : 0 ≤ x + t := by linarith
    refine (hpos _ hy).trans ?_
    have h1 : phi (x + t) ≤ phi (x - η) := G1_phi_anti (by linarith) (by linarith)
    have h2 : (1 + (x + t)) ^ (k - 1) ≤ (1 + x + η) ^ (k - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have h3 : 0 ≤ (1 + (x + t)) ^ (k - 1) := pow_nonneg (by linarith) _
    have h4 := phi_pos (x + t)
    have h5 : 0 ≤ (1 + x + η) ^ (k - 1) := pow_nonneg (by linarith) _
    gcongr
  · refine (hglob _).trans ?_
    have : |x + t| ≤ |x| + η := (abs_add_le _ _).trans (by linarith)
    have h6 : (1 + |x + t|) ^ k ≤ (1 + |x| + η) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    linarith
theorem L1_le_Lmaj (η x t : ℝ) (hη : 0 ≤ η) (ht : |t| ≤ η) : |L1 (x + t)| ≤ Lmaj 1 η x :=
  G1_Lmaj_gen 1 L1 (fun x => by simpa using abs_L1_le x)
    (fun x hx => by simpa using abs_L1_le_pos x hx) η x t hη ht
theorem L2_le_Lmaj (η x t : ℝ) (hη : 0 ≤ η) (ht : |t| ≤ η) : |L2 (x + t)| ≤ Lmaj 2 η x :=
  G1_Lmaj_gen 2 L2 abs_L2_le (fun x hx => by simpa using abs_L2_le_pos x hx) η x t hη ht
theorem L3_le_Lmaj (η x t : ℝ) (hη : 0 ≤ η) (ht : |t| ≤ η) : |L3 (x + t)| ≤ Lmaj 3 η x :=
  G1_Lmaj_gen 3 L3 abs_L3_le (fun x hx => by simpa using abs_L3_le_pos x hx) η x t hη ht
theorem L4_le_Lmaj (η x t : ℝ) (hη : 0 ≤ η) (ht : |t| ≤ η) : |L4 (x + t)| ≤ Lmaj 4 η x :=
  G1_Lmaj_gen 4 L4 abs_L4_le (fun x hx => by simpa using abs_L4_le_pos x hx) η x t hη ht
instance stdG_isProb (k : ℕ) : IsProbabilityMeasure (stdG k) := by
  unfold stdG; infer_instance
theorem stdG_orthF {d : ℕ} (ε : ℝ) (hε : 0 < ε) (u x : Fin d → ℝ) :
    (stdG d).real {g | ∀ j, x j + ε * g j ≤ u j} = orthF ε u x := by
  have hset : {g : Fin d → ℝ | ∀ j, x j + ε * g j ≤ u j} =
      Set.univ.pi (fun j => Set.Iic ((u j - x j) / ε)) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Iic]
    refine forall_congr' fun j => ?_
    rw [le_div_iff₀ hε]
    constructor <;> intro h <;> linarith
  rw [hset, measureReal_def, stdG, Measure.pi_pi, ENNReal.toReal_prod]
  unfold orthF prodPhi zv
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← measureReal_def, gaussianReal_Iic]
end OPI
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
namespace OPI
lemma G2_pow4 (t : ℝ) (ht : 0 ≤ t) : (1 + t) ^ 4 ≤ 256 * Real.exp t := by
  have h1 : 1 + t / 4 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
  have h2 : (1 + t / 4) ^ 4 ≤ Real.exp (t / 4) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
  have h3 : Real.exp (t / 4) ^ 4 = Real.exp t := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : (1 + t) ^ 4 ≤ 256 * (1 + t / 4) ^ 4 := by
    have := pow_le_pow_left₀ (by linarith) (show 1 + t ≤ 4 * (1 + t / 4) by linarith) 4
    rw [mul_pow] at this; norm_num at this; linarith
  rw [← h3]; linarith
lemma G2_powle (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : n ≤ 4) : (1 + t) ^ n ≤ 256 * Real.exp t :=
  le_trans (pow_le_pow_right₀ (by linarith) hn) (G2_pow4 t ht)
lemma G2_phi_le_exp (x : ℝ) : phi x ≤ Real.exp (-x ^ 2 / 2) := by
  rw [phi_eq]
  have h : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  exact div_le_self (Real.exp_pos _).le h
lemma G2_key (v : ℝ) (hv : 0 ≤ v) (n : ℕ) (hn : n ≤ 4) :
    (1 + v) ^ n * Real.exp (-v ^ 2 / 2) ≤ 256 * Real.exp 1 * Real.exp (-v ^ 2 / 4) := by
  have h1 := G2_powle v hv n hn
  have h2 : Real.exp v * Real.exp (-v ^ 2 / 2) ≤ Real.exp 1 * Real.exp (-v ^ 2 / 4) := by
    rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (v - 2)]
  calc (1 + v) ^ n * Real.exp (-v ^ 2 / 2) ≤ 256 * Real.exp v * Real.exp (-v ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 256 * (Real.exp v * Real.exp (-v ^ 2 / 2)) := by ring
    _ ≤ 256 * (Real.exp 1 * Real.exp (-v ^ 2 / 4)) := by gcongr
    _ = _ := by ring
lemma G2_Lmaj_nonneg (k : ℕ) (η x : ℝ) (hη : 0 ≤ η) : 0 ≤ Lmaj k η x := by
  unfold Lmaj
  split_ifs with h
  · have : 0 ≤ 1 + x + η := by linarith
    have := phi_pos (x - η)
    positivity
  · positivity
lemma G2_Lmaj_right (k : ℕ) (hk : k ≤ 4) (E η x : ℝ) (hη : 0 ≤ η) (hE : η ≤ E) (hx : η ≤ x) :
    Lmaj k η x ≤ 1000 * (1 + 2 * E) ^ 4 * (256 * Real.exp 1) * Real.exp (-(x - η) ^ 2 / 4) := by
  unfold Lmaj
  rw [if_pos hx]
  set v := x - η with hv
  have hv0 : 0 ≤ v := by linarith
  have hb : 1 + x + η ≤ (1 + 2 * E) * (1 + v) := by nlinarith
  have hn : k - 1 ≤ 4 := by omega
  have h1 : (1 + x + η) ^ (k - 1) ≤ (1 + 2 * E) ^ 4 * (1 + v) ^ (k - 1) := by
    calc (1 + x + η) ^ (k - 1) ≤ ((1 + 2 * E) * (1 + v)) ^ (k - 1) :=
          pow_le_pow_left₀ (by linarith) hb _
      _ = (1 + 2 * E) ^ (k - 1) * (1 + v) ^ (k - 1) := by rw [mul_pow]
      _ ≤ (1 + 2 * E) ^ 4 * (1 + v) ^ (k - 1) := by
          gcongr
          linarith
  have h2 := G2_key v hv0 (k - 1) hn
  have h3 := G2_phi_le_exp v
  have hp := phi_pos v
  have hpow : 0 ≤ (1 + x + η) ^ (k - 1) := pow_nonneg (by linarith) _
  have hpow2 : 0 ≤ (1 + v) ^ (k - 1) := pow_nonneg (by linarith) _
  calc 1000 * (1 + x + η) ^ (k - 1) * phi v
      ≤ 1000 * ((1 + 2 * E) ^ 4 * (1 + v) ^ (k - 1)) * Real.exp (-v ^ 2 / 2) := by gcongr
    _ = 1000 * (1 + 2 * E) ^ 4 * ((1 + v) ^ (k - 1) * Real.exp (-v ^ 2 / 2)) := by ring
    _ ≤ 1000 * (1 + 2 * E) ^ 4 * (256 * Real.exp 1 * Real.exp (-v ^ 2 / 4)) := by
        have : 0 ≤ 1 + 2 * E := by linarith
        gcongr
    _ = _ := by ring
noncomputable def G2_cA (K : ℝ) : ℝ :=
  1000 * (5 + 4 * K) ^ 4 * (256 * Real.exp 1) + 2000 * (5 + 4 * K) ^ 4 * Real.exp (4 * K + 8 * K ^ 2)
    + 1000 * (5 + 4 * K) ^ 4 / (1 - Phi (4 * K))
lemma G2_p_pos (y : ℝ) : 0 < 1 - Phi y := by linarith [Phi_lt_one y]
lemma G2_cA_pos (K : ℝ) (hK : 0 ≤ K) : 0 < G2_cA K := by
  unfold G2_cA
  have := G2_p_pos (4 * K)
  positivity
lemma G2_base (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (k : ℕ) (hk : k ≤ 4) (y : ℝ) (hy0 : 0 ≤ y)
    (hy : y ≤ 1 + 4 * K + 4 * L) : y ^ k ≤ (5 + 4 * K) ^ 4 * (1 + L) ^ k := by
  have h1 : y ≤ (5 + 4 * K) * (1 + L) := by nlinarith
  calc y ^ k ≤ ((5 + 4 * K) * (1 + L)) ^ k := pow_le_pow_left₀ hy0 h1 k
    _ = (5 + 4 * K) ^ k * (1 + L) ^ k := mul_pow _ _ _
    _ ≤ (5 + 4 * K) ^ 4 * (1 + L) ^ k := by
        gcongr
        linarith
lemma G2_coordA (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 4) (K L η x D : ℝ) (hK : 0 ≤ K) (hL : 1 / 2 ≤ L)
    (hη : 0 ≤ η) (hηL : η * L ≤ K) (hηK : η ≤ 2 * K) (hx : -(η + 4 * L) ≤ x) (hD : 0 < D)
    (hdD : Real.exp (-L ^ 2) ≤ 1 / D) :
    Lmaj k η x ≤ G2_cA K * (1 + L) ^ k * (1 / D + (1 - Phi (x + η))) := by
  have hp := G2_p_pos (x + η)
  have hp0 := G2_p_pos (4 * K)
  have hD' : 0 < 1 / D := by positivity
  have hLk : 0 ≤ (1 + L) ^ k := pow_nonneg (by linarith) _
  have hc5 : 0 ≤ (5 + 4 * K) ^ 4 := by positivity
  set t1 := 1000 * (5 + 4 * K) ^ 4 * (256 * Real.exp 1)
  set t2 := 2000 * (5 + 4 * K) ^ 4 * Real.exp (4 * K + 8 * K ^ 2)
  set t3 := 1000 * (5 + 4 * K) ^ 4 / (1 - Phi (4 * K))
  have ht1 : 0 ≤ t1 := by positivity
  have ht2 : 0 ≤ t2 := by positivity
  have ht3 : 0 ≤ t3 := by positivity
  have hcA : G2_cA K = t1 + t2 + t3 := rfl
  suffices h : Lmaj k η x ≤ t1 * (1 + L) ^ k * (1 / D) ∨
      Lmaj k η x ≤ t2 * (1 + L) ^ k * (1 - Phi (x + η)) ∨
      Lmaj k η x ≤ t3 * (1 + L) ^ k * (1 - Phi (x + η)) by
    rw [hcA]
    have e1 := mul_nonneg ht1 hLk
    have e2 := mul_nonneg ht2 hLk
    have e3 := mul_nonneg ht3 hLk
    have f1 := mul_nonneg e1 hp.le
    have f2 := mul_nonneg e2 hD'.le
    have f3 := mul_nonneg e3 hD'.le
    have f4 := mul_nonneg e2 hp.le
    have f5 := mul_nonneg e3 hp.le
    have f6 := mul_nonneg e1 hD'.le
    have hexp : (t1 + t2 + t3) * (1 + L) ^ k * (1 / D + (1 - Phi (x + η))) =
      t1 * (1 + L) ^ k * (1 / D) + t1 * (1 + L) ^ k * (1 - Phi (x + η)) +
      t2 * (1 + L) ^ k * (1 / D) + t2 * (1 + L) ^ k * (1 - Phi (x + η)) +
      t3 * (1 + L) ^ k * (1 / D) + t3 * (1 + L) ^ k * (1 - Phi (x + η)) := by ring
    rw [hexp]
    rcases h with h | h | h <;> linarith
  by_cases hxη : η ≤ x
  · by_cases hfar : η + 2 * L ≤ x
    · left
      have h1 := G2_Lmaj_right k hk (2 * K) η x hη hηK hxη
      have h2 : Real.exp (-(x - η) ^ 2 / 4) ≤ 1 / D := by
        refine le_trans (Real.exp_le_exp.mpr ?_) hdD
        nlinarith
      have h3 : 1000 * (1 + 2 * (2 * K)) ^ 4 * (256 * Real.exp 1) ≤ t1 := by
        have : (1 + 2 * (2 * K)) ^ 4 ≤ (5 + 4 * K) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        have := Real.exp_pos 1
        simp only [t1]; gcongr
      have h4 : 1 ≤ (1 + L) ^ k := one_le_pow₀ (by linarith)
      calc Lmaj k η x ≤ 1000 * (1 + 2 * (2 * K)) ^ 4 * (256 * Real.exp 1) * Real.exp (-(x - η) ^ 2 / 4) := h1
        _ ≤ t1 * (1 / D) := by gcongr
        _ ≤ t1 * (1 + L) ^ k * (1 / D) := by nlinarith [mul_nonneg ht1 hD'.le]
    · right; left
      push Not at hfar
      unfold Lmaj; rw [if_pos hxη]
      set v := x - η with hv
      have hv0 : 0 ≤ v := by linarith
      have hphi : phi v = phi (x + η) * Real.exp (2 * η * v + 2 * η ^ 2) := by
        rw [phi_eq, phi_eq, div_mul_eq_mul_div, ← Real.exp_add]
        congr 2; rw [hv]; ring
      have htail := phi_le_tail (x + η) (by linarith)
      have hexp : Real.exp (2 * η * v + 2 * η ^ 2) ≤ Real.exp (4 * K + 8 * K ^ 2) := by
        apply Real.exp_le_exp.mpr
        have : η * v ≤ 2 * K := by nlinarith
        nlinarith
      have hb := G2_base K L hK (by linarith) k hk (1 + x + η) (by linarith) (by linarith)
      have hkk : (1 + x + η) ^ (k - 1) * (1 + x + η) = (1 + x + η) ^ k := by
        rw [← pow_succ]; congr 1; omega
      have hpos : 0 ≤ (1 + x + η) ^ (k - 1) := pow_nonneg (by linarith) _
      have hphi0 := phi_pos (x + η)
      calc 1000 * (1 + x + η) ^ (k - 1) * phi v
          = 1000 * (1 + x + η) ^ (k - 1) * phi (x + η) * Real.exp (2 * η * v + 2 * η ^ 2) := by
            rw [hphi]; ring
        _ ≤ 1000 * (1 + x + η) ^ (k - 1) * (2 * (1 + (x + η)) * (1 - Phi (x + η))) *
              Real.exp (4 * K + 8 * K ^ 2) := by
            have : 0 ≤ 1 + (x + η) := by linarith
            gcongr
        _ = 2000 * ((1 + x + η) ^ (k - 1) * (1 + x + η)) * Real.exp (4 * K + 8 * K ^ 2) *
              (1 - Phi (x + η)) := by ring
        _ ≤ 2000 * ((5 + 4 * K) ^ 4 * (1 + L) ^ k) * Real.exp (4 * K + 8 * K ^ 2) *
              (1 - Phi (x + η)) := by rw [hkk]; gcongr
        _ = t2 * (1 + L) ^ k * (1 - Phi (x + η)) := by simp only [t2]; ring
  · right; right
    push Not at hxη
    unfold Lmaj; rw [if_neg (not_le.mpr hxη)]
    have habs : |x| ≤ η + 4 * L := by rw [abs_le]; constructor <;> linarith
    have hb := G2_base K L hK (by linarith) k hk (1 + |x| + η) (by positivity) (by linarith)
    have hmono : 1 - Phi (4 * K) ≤ 1 - Phi (x + η) := by
      have := Phi_mono (show x + η ≤ 4 * K by linarith); linarith
    have hratio : 1 ≤ (1 - Phi (x + η)) / (1 - Phi (4 * K)) := by
      rw [le_div_iff₀ hp0]; linarith
    calc 1000 * (1 + |x| + η) ^ k ≤ 1000 * ((5 + 4 * K) ^ 4 * (1 + L) ^ k) := by gcongr
      _ = 1000 * (5 + 4 * K) ^ 4 * (1 + L) ^ k * 1 := by ring
      _ ≤ 1000 * (5 + 4 * K) ^ 4 * (1 + L) ^ k * ((1 - Phi (x + η)) / (1 - Phi (4 * K))) := by
          gcongr
      _ = t3 * (1 + L) ^ k * (1 - Phi (x + η)) := by simp only [t3]; field_simp
lemma G2_key' (v : ℝ) (hv : 0 ≤ v) (n : ℕ) (hn : n ≤ 4) :
    (1 + v) ^ n * Real.exp (-v ^ 2 / 4) ≤ 256 * Real.exp 1 := by
  have h1 := G2_powle v hv n hn
  have h2 : Real.exp v * Real.exp (-v ^ 2 / 4) ≤ Real.exp 1 := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (v - 2)]
  calc (1 + v) ^ n * Real.exp (-v ^ 2 / 4) ≤ 256 * Real.exp v * Real.exp (-v ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 256 * (Real.exp v * Real.exp (-v ^ 2 / 4)) := by ring
    _ ≤ 256 * Real.exp 1 := by gcongr
noncomputable def G2_cB (K : ℝ) : ℝ := 1000 * (1 + 4 * K) ^ 4 * (256 * Real.exp 1)
lemma G2_cB_pos (K : ℝ) (hK : 0 ≤ K) : 0 < G2_cB K := by unfold G2_cB; positivity
lemma G2_coordR (k : ℕ) (hk : k ≤ 4) (K η x : ℝ) (hK : 0 ≤ K) (hη : 0 ≤ η) (hηK : η ≤ 2 * K)
    (hx : η ≤ x) : Lmaj k η x ≤ G2_cB K * Real.exp (-(x - η) ^ 2 / 4) := by
  have := G2_Lmaj_right k hk (2 * K) η x hη hηK hx
  unfold G2_cB; convert this using 3; ring
lemma G2_coordB (k : ℕ) (hk : k ≤ 4) (K η x m : ℝ) (hK : 0 ≤ K) (hη : 0 ≤ η) (hηK : η ≤ 2 * K)
    (hxm : m ≤ x) (hm : m + η ≤ 0) : Lmaj k η x ≤ G2_cB K * (1 + -(m + η)) ^ k := by
  set w := -(m + η) with hw
  have hw0 : 0 ≤ w := by linarith
  have h1w : 1 ≤ (1 + w) ^ k := one_le_pow₀ (by linarith)
  have hcB := G2_cB_pos K hK
  by_cases hxη : η ≤ x
  · refine le_trans (G2_coordR k hk K η x hK hη hηK hxη) ?_
    have : Real.exp (-(x - η) ^ 2 / 4) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr; nlinarith [sq_nonneg (x - η)]
    nlinarith
  · push Not at hxη
    unfold Lmaj; rw [if_neg (not_le.mpr hxη)]
    have habs : |x| ≤ w + η := by rw [abs_le]; constructor <;> linarith
    have hb : 1 + |x| + η ≤ (1 + 4 * K) * (1 + w) := by nlinarith
    have h2 : (1 + |x| + η) ^ k ≤ (1 + 4 * K) ^ 4 * (1 + w) ^ k := by
      calc (1 + |x| + η) ^ k ≤ ((1 + 4 * K) * (1 + w)) ^ k := pow_le_pow_left₀ (by positivity) hb k
        _ = (1 + 4 * K) ^ k * (1 + w) ^ k := mul_pow _ _ _
        _ ≤ (1 + 4 * K) ^ 4 * (1 + w) ^ k := by gcongr; linarith
    have h3 : (1 : ℝ) ≤ 256 * Real.exp 1 := by
      have := Real.add_one_le_exp 1; linarith
    unfold G2_cB
    have h4 : 0 ≤ (1 + 4 * K) ^ 4 * (1 + w) ^ k := by positivity
    calc 1000 * (1 + |x| + η) ^ k ≤ 1000 * ((1 + 4 * K) ^ 4 * (1 + w) ^ k) := by gcongr
      _ = 1000 * ((1 + 4 * K) ^ 4 * (1 + w) ^ k) * 1 := by ring
      _ ≤ 1000 * ((1 + 4 * K) ^ 4 * (1 + w) ^ k) * (256 * Real.exp 1) := by gcongr
      _ = _ := by ring
lemma G2_prod_le_exp {d : ℕ} (y : Fin d → ℝ) :
    prodPhi y ≤ Real.exp (-∑ j, (1 - Phi (y j))) := by
  unfold prodPhi
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro j _; exact (Phi_pos _).le
  · intro j _; have := Real.add_one_le_exp (-(1 - Phi (y j))); linarith
lemma G2_prodPhi_nonneg {d : ℕ} (y : Fin d → ℝ) : 0 ≤ prodPhi y := by
  unfold prodPhi; exact Finset.prod_nonneg fun j _ => (Phi_pos _).le
lemma G2_prod_le_single {d : ℕ} (y : Fin d → ℝ) (j0 : Fin d) : prodPhi y ≤ Phi (y j0) := by
  unfold prodPhi
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0)]
  have h1 : ∏ j ∈ Finset.univ.erase j0, Phi (y j) ≤ 1 :=
    Finset.prod_le_one (fun j _ => (Phi_pos _).le) (fun j _ => (Phi_lt_one _).le)
  have := Phi_pos (y j0)
  nlinarith [Finset.prod_nonneg fun j (_ : j ∈ Finset.univ.erase j0) => (Phi_pos (y j)).le]
lemma G2_logfacts (d : ℕ) (hd : 2 ≤ d) :
    1 / 2 ≤ Real.sqrt (Real.log d) ∧ Real.sqrt (Real.log d) ^ 2 = Real.log d ∧
    Real.exp (-Real.sqrt (Real.log d) ^ 2) ≤ 1 / (d:ℝ) ∧ (2:ℝ) ≤ d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hlog : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd'
  have hl2 := Real.log_two_gt_d9
  have hpos : 0 ≤ Real.log d := by linarith
  have hsq := Real.sq_sqrt hpos
  refine ⟨?_, hsq, ?_, hd'⟩
  · rw [show (1/2:ℝ) = Real.sqrt (1/4) by
      rw [show (1/4:ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [hsq, Real.exp_neg, Real.exp_log (by linarith), one_div]
lemma G2_dpow (d : ℕ) (hd : 2 ≤ d) (N : ℕ) (hN : N ≤ 4) (w : ℝ)
    (hw : 4 * Real.sqrt (Real.log d) ≤ w) : (d:ℝ) ^ N ≤ Real.exp (w ^ 2 / 4) := by
  obtain ⟨hL, hL2, -, hd'⟩ := G2_logfacts d hd
  have h1 : (d:ℝ) ^ N ≤ (d:ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) hN
  have h2 : (d:ℝ) ^ 4 = Real.exp (4 * Real.log d) := by
    rw [show (4:ℝ) * Real.log d = ((4:ℕ):ℝ) * Real.log d by norm_num, Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have h3 : 4 * Real.log d ≤ w ^ 2 / 4 := by
    rw [← hL2]; nlinarith
  rw [h2] at h1
  exact le_trans h1 (Real.exp_le_exp.mpr h3)
lemma G2_master (K : ℝ) (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ η : ℝ, 0 ≤ η →
    η ≤ K / Real.sqrt (Real.log d) → ∀ z : Fin d → ℝ, ∃ R Y : ℝ, 0 ≤ R ∧ 1 ≤ Y ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 → aMaj k η z ≤ R ^ k * Y) ∧
    ∀ N : ℕ, N ≤ 4 → prodPhi (fun j => z j + η) * R ^ N * Y ^ N ≤
      C * (1 + Real.sqrt (Real.log d)) ^ N := by
  have hA := G2_cA_pos K hK
  have hB := G2_cB_pos K hK
  set cA1 := G2_cA K + 1 with hcA1
  set cB1 := G2_cB K + 1 with hcB1
  have hA1 : 1 ≤ cA1 := by linarith
  have hB1 : 1 ≤ cB1 := by linarith
  have he := Real.exp_pos 1
  refine ⟨256 * cA1 ^ 4 + 256 * Real.exp 1 * cB1 ^ 4, by positivity, ?_⟩
  intro d hd η hη hηK z
  obtain ⟨hL, hL2, hexpL, hd'⟩ := G2_logfacts d hd
  set L := Real.sqrt (Real.log d) with hLdef
  have hL0 : 0 < L := by linarith
  have hD : (0:ℝ) < d := by linarith
  have hηL : η * L ≤ K := by rwa [le_div_iff₀ hL0] at hηK
  have hη2 : η ≤ 2 * K := by
    have : K / L ≤ 2 * K := by rw [div_le_iff₀ hL0]; nlinarith
    linarith
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ z hne
  have hLN : ∀ N : ℕ, 1 ≤ (1 + L) ^ N := fun N => one_le_pow₀ (by linarith)
  have hP0 := G2_prodPhi_nonneg (fun j => z j + η)
  by_cases hfar : -(η + 4 * L) ≤ z j0
  · 
    set T := ∑ j, (1 - Phi (z j + η)) with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => (G2_p_pos _).le
    refine ⟨1 + L, cA1 * (1 + T), by linarith, ?_, ?_, ?_⟩
    · nlinarith
    · intro k hk1 hk4
      unfold aMaj
      have hsum : ∑ j : Fin d, (1 / (d:ℝ) + (1 - Phi (z j + η))) = 1 + T := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      calc ∑ j, Lmaj k η (z j)
          ≤ ∑ j, G2_cA K * (1 + L) ^ k * (1 / (d:ℝ) + (1 - Phi (z j + η))) := by
            apply Finset.sum_le_sum; intro j _
            exact G2_coordA k hk1 hk4 K L η (z j) d hK hL hη hηL hη2
              (le_trans hfar (hj0 j (Finset.mem_univ _))) hD hexpL
        _ = G2_cA K * (1 + L) ^ k * (1 + T) := by rw [← Finset.mul_sum, hsum]
        _ ≤ (1 + L) ^ k * (cA1 * (1 + T)) := by
            have := hLN k
            have h2 : G2_cA K * (1 + T) ≤ cA1 * (1 + T) := by nlinarith
            nlinarith
    · intro N hN
      have hP := G2_prod_le_exp (fun j => z j + η)
      have h1 : Real.exp (-T) * (1 + T) ^ N ≤ 256 := by
        have := G2_powle T hT0 N hN
        calc Real.exp (-T) * (1 + T) ^ N ≤ Real.exp (-T) * (256 * Real.exp T) := by gcongr
          _ = 256 := by rw [mul_left_comm, ← Real.exp_add]; simp
      have h2 : cA1 ^ N ≤ cA1 ^ 4 := pow_le_pow_right₀ hA1 hN
      have h3 : 0 ≤ Real.exp (-T) * (1 + T) ^ N := by positivity
      have h4 : 0 ≤ (1 + L) ^ N := by positivity
      calc prodPhi (fun j => z j + η) * (1 + L) ^ N * (cA1 * (1 + T)) ^ N
          ≤ Real.exp (-T) * (1 + L) ^ N * (cA1 * (1 + T)) ^ N := by gcongr
        _ = (Real.exp (-T) * (1 + T) ^ N) * cA1 ^ N * (1 + L) ^ N := by rw [mul_pow]; ring
        _ ≤ 256 * cA1 ^ 4 * (1 + L) ^ N := by gcongr
        _ ≤ (256 * cA1 ^ 4 + 256 * Real.exp 1 * cB1 ^ 4) * (1 + L) ^ N := by
            have : 0 ≤ 256 * Real.exp 1 * cB1 ^ 4 := by positivity
            nlinarith
  · push Not at hfar
    set w := -(z j0 + η) with hw
    have hw4 : 4 * L ≤ w := by linarith
    have hw0 : 0 ≤ w := by linarith
    refine ⟨1 + w, (d:ℝ) * cB1, by linarith, by nlinarith, ?_, ?_⟩
    · intro k hk1 hk4
      unfold aMaj
      have h1w : 1 ≤ (1 + w) ^ k := one_le_pow₀ (by linarith)
      calc ∑ j, Lmaj k η (z j) ≤ ∑ _j : Fin d, G2_cB K * (1 + w) ^ k := by
            apply Finset.sum_le_sum; intro j _
            exact G2_coordB k hk4 K η (z j) (z j0) hK hη hη2 (hj0 j (Finset.mem_univ _))
              (by linarith)
        _ = (d:ℝ) * (G2_cB K * (1 + w) ^ k) := by simp
        _ ≤ (1 + w) ^ k * ((d:ℝ) * cB1) := by
            have : G2_cB K * (1 + w) ^ k ≤ cB1 * (1 + w) ^ k := by nlinarith
            nlinarith
    · intro N hN
      have hP := G2_prod_le_single (fun j => z j + η) j0
      have hΦ := Phi_le_of_nonpos (z j0 + η) (by linarith)
      have hsq : (z j0 + η) ^ 2 = w ^ 2 := by rw [hw]; ring
      have hP' : prodPhi (fun j => z j + η) ≤ Real.exp (-w ^ 2 / 2) := by
        have := Real.exp_pos (-w ^ 2 / 2)
        rw [hsq] at hΦ; linarith
      have hdN := G2_dpow d hd N hN w hw4
      have hk := G2_key' w hw0 N hN
      have hc : cB1 ^ N ≤ cB1 ^ 4 := pow_le_pow_right₀ hB1 hN
      have hexp : Real.exp (-w ^ 2 / 2) * Real.exp (w ^ 2 / 4) = Real.exp (-w ^ 2 / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 : 0 ≤ (1 + w) ^ N := by positivity
      have h4 : 1 ≤ (1 + L) ^ N := hLN N
      calc prodPhi (fun j => z j + η) * (1 + w) ^ N * ((d:ℝ) * cB1) ^ N
          ≤ Real.exp (-w ^ 2 / 2) * (1 + w) ^ N * ((d:ℝ) ^ N * cB1 ^ N) := by
            rw [mul_pow]; gcongr
        _ ≤ Real.exp (-w ^ 2 / 2) * (1 + w) ^ N * (Real.exp (w ^ 2 / 4) * cB1 ^ 4) := by
            gcongr
        _ = ((1 + w) ^ N * Real.exp (-w ^ 2 / 4)) * cB1 ^ 4 := by rw [← hexp]; ring
        _ ≤ (256 * Real.exp 1) * cB1 ^ 4 := by gcongr
        _ ≤ (256 * cA1 ^ 4 + 256 * Real.exp 1 * cB1 ^ 4) * (1 + L) ^ N := by
            have : 0 ≤ 256 * cA1 ^ 4 := by positivity
            have : 0 ≤ 256 * Real.exp 1 * cB1 ^ 4 := by positivity
            nlinarith
lemma G2_poly4 (R Y F a1 a2 a3 a4 : ℝ) (hR : 0 ≤ R) (hY : 1 ≤ Y) (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (b1 : a1 ≤ R * Y * F) (b2 : a2 ≤ R ^ 2 * Y * F) (b3 : a3 ≤ R ^ 3 * Y * F)
    (b4 : a4 ≤ R ^ 4 * Y * F) :
    a1 ^ 4 + 6 * a1 ^ 2 * a2 + 3 * a2 ^ 2 + 4 * a1 * a3 + a4 ≤ 15 * (R ^ 4 * Y ^ 4 * F) := by
  have hR4 : 0 ≤ R ^ 4 := by positivity
  have hY0 : 0 ≤ Y := by linarith
  have key : ∀ i j : ℕ, i ≠ 0 → j ≤ 4 → R ^ 4 * Y ^ j * F ^ i ≤ R ^ 4 * Y ^ 4 * F := by
    intro i j hi hj
    have := pow_le_pow_right₀ hY hj
    have := pow_le_of_le_one hF0 hF1 hi
    have : 0 ≤ F ^ i := by positivity
    have : 0 ≤ Y ^ j := by positivity
    gcongr
  have m1 : a1 ^ 4 ≤ R ^ 4 * Y ^ 4 * F ^ 4 := by
    calc a1 ^ 4 ≤ (R * Y * F) ^ 4 := by gcongr
      _ = _ := by ring
  have m2 : a1 ^ 2 * a2 ≤ R ^ 4 * Y ^ 3 * F ^ 3 := by
    calc a1 ^ 2 * a2 ≤ (R * Y * F) ^ 2 * (R ^ 2 * Y * F) := by gcongr
      _ = _ := by ring
  have m3 : a2 ^ 2 ≤ R ^ 4 * Y ^ 2 * F ^ 2 := by
    calc a2 ^ 2 ≤ (R ^ 2 * Y * F) ^ 2 := by gcongr
      _ = _ := by ring
  have m4 : a1 * a3 ≤ R ^ 4 * Y ^ 2 * F ^ 2 := by
    calc a1 * a3 ≤ (R * Y * F) * (R ^ 3 * Y * F) := by gcongr
      _ = _ := by ring
  have m5 : a4 ≤ R ^ 4 * Y ^ 1 * F ^ 1 := by simpa using b4
  have k1 := key 4 4 (by norm_num) le_rfl
  have k2 := key 3 3 (by norm_num) (by norm_num)
  have k3 := key 2 2 (by norm_num) (by norm_num)
  have k5 := key 1 1 (by norm_num) (by norm_num)
  nlinarith
lemma G2_poly2 (R Y a1 a2 : ℝ) (hR : 0 ≤ R) (hY : 1 ≤ Y) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (b1 : a1 ≤ R * Y) (b2 : a2 ≤ R ^ 2 * Y) : a1 ^ 2 + a2 ≤ 2 * (R ^ 2 * Y ^ 2) := by
  have m1 : a1 ^ 2 ≤ R ^ 2 * Y ^ 2 := by
    calc a1 ^ 2 ≤ (R * Y) ^ 2 := by gcongr
      _ = _ := by ring
  have : R ^ 2 * Y ≤ R ^ 2 * Y ^ 2 := by
    have : Y ≤ Y ^ 2 := by nlinarith
    have : 0 ≤ R ^ 2 := by positivity
    nlinarith
  linarith
lemma G2_aMaj_nonneg (k : ℕ) (η : ℝ) (hη : 0 ≤ η) {d : ℕ} (z : Fin d → ℝ) : 0 ≤ aMaj k η z :=
  Finset.sum_nonneg fun j _ => G2_Lmaj_nonneg k η (z j) hη
lemma G2_onepL (d : ℕ) (hd : 2 ≤ d) (N : ℕ) :
    (1 + Real.sqrt (Real.log d)) ^ N ≤ 3 ^ N * Real.sqrt (Real.log d) ^ N := by
  obtain ⟨hL, -, -, -⟩ := G2_logfacts d hd
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) N
theorem Q4_le (K : ℝ) (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ η : ℝ, 0 ≤ η →
    η ≤ K / Real.sqrt (Real.log d) → ∀ z : Fin d → ℝ, Q4 η z ≤ C * Real.log d ^ 2 := by
  obtain ⟨C, hC, hM⟩ := G2_master K hK
  refine ⟨15 * C * 81, by positivity, ?_⟩
  intro d hd η hη hηK z
  obtain ⟨R, Y, hR, hY, hA, hP⟩ := hM d hd η hη hηK z
  have hpoly := G2_poly4 R Y 1 (aMaj 1 η z) (aMaj 2 η z) (aMaj 3 η z) (aMaj 4 η z) hR hY
    zero_le_one le_rfl (G2_aMaj_nonneg _ _ hη z) (G2_aMaj_nonneg _ _ hη z)
    (G2_aMaj_nonneg _ _ hη z) (G2_aMaj_nonneg _ _ hη z)
    (by simpa using hA 1 le_rfl (by norm_num)) (by simpa using hA 2 (by norm_num) (by norm_num))
    (by simpa using hA 3 (by norm_num) (by norm_num)) (by simpa using hA 4 (by norm_num) le_rfl)
  have hP4 := hP 4 le_rfl
  have hP0 := G2_prodPhi_nonneg (fun j => z j + η)
  have h3 := G2_onepL d hd 4
  obtain ⟨hL, hL2, -, -⟩ := G2_logfacts d hd
  have hL4 : Real.sqrt (Real.log d) ^ 4 = Real.log d ^ 2 := by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, hL2]
  unfold Q4
  calc prodPhi (fun j => z j + η) * (aMaj 1 η z ^ 4 + 6 * aMaj 1 η z ^ 2 * aMaj 2 η z +
        3 * aMaj 2 η z ^ 2 + 4 * aMaj 1 η z * aMaj 3 η z + aMaj 4 η z)
      ≤ prodPhi (fun j => z j + η) * (15 * (R ^ 4 * Y ^ 4 * 1)) := by gcongr
    _ = 15 * (prodPhi (fun j => z j + η) * R ^ 4 * Y ^ 4) := by ring
    _ ≤ 15 * (C * (1 + Real.sqrt (Real.log d)) ^ 4) := by gcongr
    _ ≤ 15 * (C * (3 ^ 4 * Real.sqrt (Real.log d) ^ 4)) := by gcongr
    _ = 15 * C * 81 * Real.log d ^ 2 := by rw [hL4]; ring
lemma G2_aSum_le {d : ℕ} (z : Fin d → ℝ) :
    aSum L1 z ≤ aMaj 1 0 z ∧ aSum L2 z ≤ aMaj 2 0 z := by
  constructor
  · unfold aSum aMaj
    apply Finset.sum_le_sum; intro j _
    simpa using L1_le_Lmaj 0 (z j) 0 le_rfl (by simp)
  · unfold aSum aMaj
    apply Finset.sum_le_sum; intro j _
    simpa using L2_le_Lmaj 0 (z j) 0 le_rfl (by simp)
lemma G2_aSum_nonneg {d : ℕ} (L : ℝ → ℝ) (z : Fin d → ℝ) : 0 ≤ aSum L z :=
  Finset.sum_nonneg fun j _ => abs_nonneg _
theorem prod_a1_le : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ z : Fin d → ℝ,
    prodPhi z * aSum L1 z ≤ C * Real.sqrt (Real.log d) := by
  obtain ⟨C, hC, hM⟩ := G2_master 0 le_rfl
  refine ⟨3 * C, by positivity, ?_⟩
  intro d hd z
  obtain ⟨R, Y, hR, hY, hA, hP⟩ := hM d hd 0 le_rfl (by simp) z
  have hP1 := hP 1 (by norm_num)
  have hz : (fun j => z j + 0) = z := by funext j; simp
  rw [hz] at hP1
  have hP0 := G2_prodPhi_nonneg z
  have h3 := G2_onepL d hd 1
  have ha := (G2_aSum_le z).1
  have hA1 := hA 1 le_rfl (by norm_num)
  calc prodPhi z * aSum L1 z ≤ prodPhi z * (R * Y) := by
        gcongr; simpa using le_trans ha hA1
    _ = prodPhi z * R ^ 1 * Y ^ 1 := by ring
    _ ≤ C * (1 + Real.sqrt (Real.log d)) ^ 1 := hP1
    _ ≤ C * (3 ^ 1 * Real.sqrt (Real.log d) ^ 1) := by gcongr
    _ = 3 * C * Real.sqrt (Real.log d) := by ring
theorem Q2_le : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ z : Fin d → ℝ,
    Q2 z ≤ C * Real.log d := by
  obtain ⟨C, hC, hM⟩ := G2_master 0 le_rfl
  refine ⟨2 * C * 9, by positivity, ?_⟩
  intro d hd z
  obtain ⟨R, Y, hR, hY, hA, hP⟩ := hM d hd 0 le_rfl (by simp) z
  have hP2 := hP 2 (by norm_num)
  have hz : (fun j => z j + 0) = z := by funext j; simp
  rw [hz] at hP2
  have hP0 := G2_prodPhi_nonneg z
  have h3 := G2_onepL d hd 2
  obtain ⟨-, hL2, -, -⟩ := G2_logfacts d hd
  have ha := G2_aSum_le z
  have hpoly := G2_poly2 R Y (aSum L1 z) (aSum L2 z) hR hY (G2_aSum_nonneg _ z)
    (G2_aSum_nonneg _ z) (by simpa using le_trans ha.1 (hA 1 le_rfl (by norm_num)))
    (le_trans ha.2 (hA 2 (by norm_num) (by norm_num)))
  unfold Q2
  calc prodPhi z * (aSum L1 z ^ 2 + aSum L2 z) ≤ prodPhi z * (2 * (R ^ 2 * Y ^ 2)) := by gcongr
    _ = 2 * (prodPhi z * R ^ 2 * Y ^ 2) := by ring
    _ ≤ 2 * (C * (1 + Real.sqrt (Real.log d)) ^ 2) := by gcongr
    _ ≤ 2 * (C * (3 ^ 2 * Real.sqrt (Real.log d) ^ 2)) := by gcongr
    _ = 2 * C * 9 * Real.log d := by rw [hL2]; ring
theorem Q4_loc (K : ℝ) (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ η : ℝ, 0 ≤ η →
    η ≤ K / Real.sqrt (Real.log d) → ∀ κ : ℝ, η ≤ κ → ∀ z : Fin d → ℝ,
    ((∀ j, κ ≤ z j) ∨ (∃ j, z j ≤ -κ)) →
    Q4 η z ≤ C * (d : ℝ) ^ 4 * Real.exp (-(κ - η) ^ 2 / 4) := by
  have hB := G2_cB_pos K hK
  set cB1 := G2_cB K + 1 with hcB1
  have hB1 : 1 ≤ cB1 := by linarith
  have he := Real.exp_pos 1
  have he1 : (1:ℝ) ≤ 256 * Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  refine ⟨15 * cB1 ^ 4 * (256 * Real.exp 1), by positivity, ?_⟩
  intro d hd η hη hηK κ hκ z hz
  obtain ⟨hL, hL2, hexpL, hd'⟩ := G2_logfacts d hd
  have hL0 : 0 < Real.sqrt (Real.log d) := by linarith
  have hη2 : η ≤ 2 * K := by
    have : K / Real.sqrt (Real.log d) ≤ 2 * K := by rw [div_le_iff₀ hL0]; nlinarith
    linarith
  have hD : (1:ℝ) ≤ d := by linarith
  set Ek := Real.exp (-(κ - η) ^ 2 / 4) with hEk
  have hEk0 : 0 < Ek := Real.exp_pos _
  have hEk1 : Ek ≤ 1 := by apply Real.exp_le_one_iff.mpr; nlinarith [sq_nonneg (κ - η)]
  have hP0 := G2_prodPhi_nonneg (fun j => z j + η)
  have hd4 : (1:ℝ) ≤ (d:ℝ) ^ 4 := one_le_pow₀ hD
  rcases hz with hz | hz
  · 
    have hA : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → aMaj k η z ≤ 1 ^ k * ((d:ℝ) * cB1) * Ek := by
      intro k hk1 hk4
      unfold aMaj
      calc ∑ j, Lmaj k η (z j) ≤ ∑ _j : Fin d, G2_cB K * Ek := by
            apply Finset.sum_le_sum; intro j _
            refine le_trans (G2_coordR k hk4 K η (z j) hK hη hη2 (le_trans hκ (hz j))) ?_
            gcongr
            apply Real.exp_le_exp.mpr
            have := hz j
            nlinarith
        _ = (d:ℝ) * (G2_cB K * Ek) := by simp
        _ ≤ 1 ^ k * ((d:ℝ) * cB1) * Ek := by
            have : G2_cB K * Ek ≤ cB1 * Ek := by nlinarith
            simp only [one_pow, one_mul]; nlinarith
    have hpoly := G2_poly4 1 ((d:ℝ) * cB1) Ek (aMaj 1 η z) (aMaj 2 η z) (aMaj 3 η z) (aMaj 4 η z)
      zero_le_one (by nlinarith) hEk0.le hEk1 (G2_aMaj_nonneg _ _ hη z) (G2_aMaj_nonneg _ _ hη z)
      (G2_aMaj_nonneg _ _ hη z) (G2_aMaj_nonneg _ _ hη z)
      (by simpa using hA 1 le_rfl (by norm_num)) (by simpa using hA 2 (by norm_num) (by norm_num))
      (by simpa using hA 3 (by norm_num) (by norm_num)) (by simpa using hA 4 (by norm_num) le_rfl)
    have hP1 : prodPhi (fun j => z j + η) ≤ 1 := by
      unfold prodPhi
      exact Finset.prod_le_one (fun j _ => (Phi_pos _).le) (fun j _ => (Phi_lt_one _).le)
    unfold Q4
    have hc : 0 ≤ 15 * (1 ^ 4 * ((d:ℝ) * cB1) ^ 4 * Ek) := by positivity
    calc prodPhi (fun j => z j + η) * (aMaj 1 η z ^ 4 + 6 * aMaj 1 η z ^ 2 * aMaj 2 η z +
          3 * aMaj 2 η z ^ 2 + 4 * aMaj 1 η z * aMaj 3 η z + aMaj 4 η z)
        ≤ 1 * (15 * (1 ^ 4 * ((d:ℝ) * cB1) ^ 4 * Ek)) := by
          apply mul_le_mul hP1 hpoly (by
            have := G2_aMaj_nonneg 1 η hη z; have := G2_aMaj_nonneg 2 η hη z
            have := G2_aMaj_nonneg 3 η hη z; have := G2_aMaj_nonneg 4 η hη z; positivity)
            zero_le_one
      _ = 15 * cB1 ^ 4 * 1 * (d:ℝ) ^ 4 * Ek := by ring
      _ ≤ 15 * cB1 ^ 4 * (256 * Real.exp 1) * (d:ℝ) ^ 4 * Ek := by gcongr
  · 
    obtain ⟨j1, hj1⟩ := hz
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨j1, Finset.mem_univ _⟩
    obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ z hne
    have hm : z j0 ≤ -κ := le_trans (hj0 j1 (Finset.mem_univ _)) hj1
    set w := -(z j0 + η) with hw
    have hwk : κ - η ≤ w := by linarith
    have hw0 : 0 ≤ w := by linarith
    have hA : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → aMaj k η z ≤ (1 + w) ^ k * ((d:ℝ) * cB1) * 1 := by
      intro k hk1 hk4
      unfold aMaj
      have h1w : 1 ≤ (1 + w) ^ k := one_le_pow₀ (by linarith)
      calc ∑ j, Lmaj k η (z j) ≤ ∑ _j : Fin d, G2_cB K * (1 + w) ^ k := by
            apply Finset.sum_le_sum; intro j _
            exact G2_coordB k hk4 K η (z j) (z j0) hK hη hη2 (hj0 j (Finset.mem_univ _))
              (by linarith)
        _ = (d:ℝ) * (G2_cB K * (1 + w) ^ k) := by simp
        _ ≤ (1 + w) ^ k * ((d:ℝ) * cB1) * 1 := by
            have : G2_cB K * (1 + w) ^ k ≤ cB1 * (1 + w) ^ k := by nlinarith
            nlinarith
    have hpoly := G2_poly4 (1 + w) ((d:ℝ) * cB1) 1 (aMaj 1 η z) (aMaj 2 η z) (aMaj 3 η z)
      (aMaj 4 η z) (by linarith) (by nlinarith) zero_le_one le_rfl (G2_aMaj_nonneg _ _ hη z)
      (G2_aMaj_nonneg _ _ hη z) (G2_aMaj_nonneg _ _ hη z) (G2_aMaj_nonneg _ _ hη z)
      (by simpa using hA 1 le_rfl (by norm_num)) (by simpa using hA 2 (by norm_num) (by norm_num))
      (by simpa using hA 3 (by norm_num) (by norm_num)) (by simpa using hA 4 (by norm_num) le_rfl)
    have hP := G2_prod_le_single (fun j => z j + η) j0
    have hΦ := Phi_le_of_nonpos (z j0 + η) (by linarith)
    have hsq : (z j0 + η) ^ 2 = w ^ 2 := by rw [hw]; ring
    have hP' : prodPhi (fun j => z j + η) ≤ Real.exp (-w ^ 2 / 2) := by
      have := Real.exp_pos (-w ^ 2 / 2)
      rw [hsq] at hΦ; linarith
    have hk := G2_key' w hw0 4 le_rfl
    have hexp : Real.exp (-w ^ 2 / 2) = Real.exp (-w ^ 2 / 4) * Real.exp (-w ^ 2 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have hEw : Real.exp (-w ^ 2 / 4) ≤ Ek := by
      apply Real.exp_le_exp.mpr
      have : (κ - η) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by linarith) hwk 2
      linarith
    have hpos : 0 ≤ aMaj 1 η z ^ 4 + 6 * aMaj 1 η z ^ 2 * aMaj 2 η z +
          3 * aMaj 2 η z ^ 2 + 4 * aMaj 1 η z * aMaj 3 η z + aMaj 4 η z := by
      have := G2_aMaj_nonneg 1 η hη z; have := G2_aMaj_nonneg 2 η hη z
      have := G2_aMaj_nonneg 3 η hη z; have := G2_aMaj_nonneg 4 η hη z; positivity
    have he4 := Real.exp_pos (-w ^ 2 / 4)
    have hw4 : 0 ≤ (1 + w) ^ 4 := pow_nonneg (by linarith) _
    unfold Q4
    calc prodPhi (fun j => z j + η) * (aMaj 1 η z ^ 4 + 6 * aMaj 1 η z ^ 2 * aMaj 2 η z +
          3 * aMaj 2 η z ^ 2 + 4 * aMaj 1 η z * aMaj 3 η z + aMaj 4 η z)
        ≤ Real.exp (-w ^ 2 / 2) * (15 * ((1 + w) ^ 4 * ((d:ℝ) * cB1) ^ 4 * 1)) :=
          mul_le_mul hP' hpoly hpos (Real.exp_pos _).le
      _ = 15 * cB1 ^ 4 * (d:ℝ) ^ 4 * (((1 + w) ^ 4 * Real.exp (-w ^ 2 / 4)) *
            Real.exp (-w ^ 2 / 4)) := by rw [hexp]; ring
      _ ≤ 15 * cB1 ^ 4 * (d:ℝ) ^ 4 * ((256 * Real.exp 1) * Ek) := by gcongr
      _ = 15 * cB1 ^ 4 * (256 * Real.exp 1) * (d:ℝ) ^ 4 * Ek := by ring
theorem Q2_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ Q2 z := by
  unfold Q2
  have := G2_prodPhi_nonneg z
  have := G2_aSum_nonneg L1 z
  have := G2_aSum_nonneg L2 z
  positivity
theorem Q4_nonneg {d : ℕ} (η : ℝ) (hη : 0 ≤ η) (z : Fin d → ℝ) : 0 ≤ Q4 η z := by
  unfold Q4
  have := G2_prodPhi_nonneg (fun j => z j + η)
  have := G2_aMaj_nonneg 1 η hη z; have := G2_aMaj_nonneg 2 η hη z
  have := G2_aMaj_nonneg 3 η hη z; have := G2_aMaj_nonneg 4 η hη z
  positivity
lemma G2_meas_phi : Measurable phi := by
  unfold phi; exact measurable_gaussianPDFReal 0 1
lemma G2_meas_Lmaj (k : ℕ) (η : ℝ) : Measurable (fun x => Lmaj k η x) := by
  unfold Lmaj
  refine Measurable.ite measurableSet_Ici ?_ ?_
  · have := G2_meas_phi
    fun_prop
  · fun_prop
lemma G2_meas_aMaj (k : ℕ) (η : ℝ) {d : ℕ} : Measurable (fun z : Fin d → ℝ => aMaj k η z) := by
  unfold aMaj
  exact Finset.measurable_sum _ fun j _ => (G2_meas_Lmaj k η).comp (measurable_pi_apply j)
theorem measurable_Q4 {d : ℕ} (η : ℝ) : Measurable (fun z : Fin d → ℝ => Q4 η z) := by
  unfold Q4
  have h1 : Measurable (fun z : Fin d → ℝ => prodPhi (fun j => z j + η)) := by
    unfold prodPhi
    exact Finset.measurable_prod _ fun j _ =>
      continuous_Phi.measurable.comp (by fun_prop : Measurable fun z : Fin d → ℝ => z j + η)
  have a1 := G2_meas_aMaj (d := d) 1 η
  have a2 := G2_meas_aMaj (d := d) 2 η
  have a3 := G2_meas_aMaj (d := d) 3 η
  have a4 := G2_meas_aMaj (d := d) 4 η
  fun_prop
end OPI
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
namespace OPI
lemma G1_prodPhi_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ prodPhi z :=
  Finset.prod_nonneg fun j _ => (Phi_pos (z j)).le
lemma G1_prodPhi_le_one {d : ℕ} (z : Fin d → ℝ) : prodPhi z ≤ 1 :=
  Finset.prod_le_one (fun j _ => (Phi_pos (z j)).le) (fun j _ => (Phi_lt_one (z j)).le)
lemma G1_hasDerivAt_shift {d : ℕ} (z : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun t => prodPhi (fun j => z j + t))
      (prodPhi (fun j => z j + s) * aSum L1 (fun j => z j + s)) s := by
  classical
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := s)
    (f := fun j t => Phi (z j + t)) (f' := fun j => phi (z j + s))
    (fun j _ => ((hasDerivAt_Phi (z j + s)).comp s ((hasDerivAt_id' s).const_add (z j))).congr_deriv
      (mul_one _))
  refine h.congr_deriv ?_
  unfold prodPhi aSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  beta_reduce
  unfold L1
  rw [abs_of_pos (lam_pos _), ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  unfold lam
  have := (Phi_pos (z i + s)).ne'
  field_simp
theorem prodPhi_shift_le : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (z : Fin d → ℝ) (w : ℝ), 0 ≤ w →
    prodPhi (fun j => z j + w) - prodPhi z ≤ C * w * Real.sqrt (Real.log d) := by
  obtain ⟨C, hC, hP⟩ := prod_a1_le
  refine ⟨C, hC, fun d hd z w hw => ?_⟩
  have hdiff : Differentiable ℝ (fun t => prodPhi (fun j => z j + t)) :=
    fun t => (G1_hasDerivAt_shift z t).differentiableAt
  have key := image_sub_le_mul_sub_of_deriv_le hdiff
    (C := C * Real.sqrt (Real.log d)) (fun t => by
      rw [(G1_hasDerivAt_shift z t).deriv]; exact hP d hd _) hw
  simp only [add_zero, sub_zero] at key
  have : (fun j => z j) = z := rfl
  rw [this] at key
  linarith
lemma G1_slice {d : ℕ} {β : Type*} (f : β → Fin d → ℝ) (c : ℝ) (hc : 0 < c) (u : Fin d → ℝ)
    (v : ℝ) (y : β) :
    (stdG d) ((fun x => (x, y)) ⁻¹' {p : (Fin d → ℝ) × β | ∀ j, c * p.1 j + f p.2 j ≤ u j + v}) =
      ENNReal.ofReal (prodPhi (fun j => (u j + v - f y j) / c)) := by
  have hset : ((fun x => (x, y)) ⁻¹' {p : (Fin d → ℝ) × β | ∀ j, c * p.1 j + f p.2 j ≤ u j + v})
      = {g | ∀ j, f y j + c * g j ≤ (fun j => u j + v) j} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    refine forall_congr' fun j => ?_
    rw [add_comm]
  rw [hset, ← ofReal_measureReal, stdG_orthF c hc]
  rfl
lemma G1_measurable_G {d : ℕ} {β : Type*} [MeasurableSpace β] (f : β → Fin d → ℝ)
    (hf : Measurable f) (c : ℝ) (u : Fin d → ℝ) (v : ℝ) :
    Measurable (fun y => prodPhi (fun j => (u j + v - f y j) / c)) := by
  unfold prodPhi
  refine Finset.measurable_prod _ fun j _ => ?_
  exact continuous_Phi.measurable.comp
    ((measurable_const.sub ((measurable_pi_apply j).comp hf)).div_const c)
lemma G1_prod_real {d : ℕ} {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (f : β → Fin d → ℝ) (hf : Measurable f) (c : ℝ) (hc : 0 < c)
    (u : Fin d → ℝ) (v : ℝ) :
    ((stdG d).prod ν).real {p : (Fin d → ℝ) × β | ∀ j, c * p.1 j + f p.2 j ≤ u j + v} =
      ∫ y, prodPhi (fun j => (u j + v - f y j) / c) ∂ν := by
  have hS : MeasurableSet {p : (Fin d → ℝ) × β | ∀ j, c * p.1 j + f p.2 j ≤ u j + v} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
    exact (((measurable_pi_apply j).comp measurable_fst).const_mul c).add
      ((measurable_pi_apply j).comp (hf.comp measurable_snd))
  rw [measureReal_def, Measure.prod_apply_symm hS]
  simp_rw [G1_slice f c hc u v]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y =>
    G1_prodPhi_nonneg _) (G1_measurable_G f hf c u v).aestronglyMeasurable]
lemma G1_strip_gen : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ {β : Type} [MeasurableSpace β]
    (ν : Measure β), IsProbabilityMeasure ν → ∀ (f : β → Fin d → ℝ), Measurable f →
    ∀ (c : ℝ), 0 < c → ∀ (u : Fin d → ℝ) (w : ℝ), 0 ≤ w →
    ((stdG d).prod ν).real {p | ∀ j, c * p.1 j + f p.2 j ≤ u j + w} -
      ((stdG d).prod ν).real {p | ∀ j, c * p.1 j + f p.2 j ≤ u j + -w} ≤
      C * (w / c) * Real.sqrt (Real.log d) := by
  obtain ⟨C, hC, hP⟩ := prodPhi_shift_le
  refine ⟨2 * C, by positivity, fun d hd β _ ν hν f hf c hc u w hw => ?_⟩
  rw [G1_prod_real ν f hf c hc u w, G1_prod_real ν f hf c hc u (-w)]
  have hint : ∀ v : ℝ, Integrable (fun y => prodPhi (fun j => (u j + v - f y j) / c)) ν := by
    intro v
    refine Integrable.of_bound (G1_measurable_G f hf c u v).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (G1_prodPhi_nonneg _)]
    exact G1_prodPhi_le_one _
  rw [← integral_sub (hint w) (hint (-w))]
  have hpt : ∀ y, prodPhi (fun j => (u j + w - f y j) / c) - prodPhi (fun j => (u j + -w - f y j) / c)
      ≤ 2 * C * (w / c) * Real.sqrt (Real.log d) := by
    intro y
    have h := hP d hd (fun j => (u j + -w - f y j) / c) (2 * w / c) (by positivity)
    have e : (fun j => (u j + -w - f y j) / c + 2 * w / c) = (fun j => (u j + w - f y j) / c) := by
      funext j; field_simp; ring
    rw [e] at h
    calc _ ≤ C * (2 * w / c) * Real.sqrt (Real.log d) := h
      _ = _ := by ring
  calc ∫ y, (prodPhi (fun j => (u j + w - f y j) / c) - prodPhi (fun j => (u j + -w - f y j) / c)) ∂ν
      ≤ ∫ _y, 2 * C * (w / c) * Real.sqrt (Real.log d) ∂ν :=
        integral_mono ((hint w).sub (hint (-w))) (integrable_const _) hpt
    _ = _ := by simp
theorem strip_le : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ν : Measure (Fin d → ℝ)),
    IsProbabilityMeasure ν → ∀ (c : ℝ), 0 < c → ∀ (u : Fin d → ℝ) (w : ℝ), 0 ≤ w →
    ((stdG d).prod ν).real {p | ∀ j, c * p.1 j + p.2 j ≤ u j + w} -
      ((stdG d).prod ν).real {p | ∀ j, c * p.1 j + p.2 j ≤ u j - w} ≤
      C * (w / c) * Real.sqrt (Real.log d) := by
  obtain ⟨C, hC, h⟩ := G1_strip_gen
  refine ⟨C, hC, fun d hd ν hν c hc u w hw => ?_⟩
  have := h d hd ν hν (fun y => y) measurable_id c hc u w hw
  simpa only [← sub_eq_add_neg] using this
theorem gaussOrth_strip : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (b : ℝ), 0 < b →
    ∀ (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (w : ℝ), 0 ≤ w →
    gaussOrth b A (fun j => u j + w) - gaussOrth b A (fun j => u j - w) ≤
      C * (w / Real.sqrt b) * Real.sqrt (Real.log d) := by
  obtain ⟨C, hC, h⟩ := G1_strip_gen
  refine ⟨C, hC, fun d hd b hb A u w hw => ?_⟩
  have hm : Measurable (fun v : Fin d → ℝ => A.mulVec v) :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have := h d hd (stdG d) inferInstance (fun v => A.mulVec v) hm (Real.sqrt b)
    (Real.sqrt_pos.2 hb) u w hw
  unfold gaussOrth
  simpa only [← sub_eq_add_neg] using this
theorem gaussOrth_mono {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ)
    (h : u ≤ v) : gaussOrth b A u ≤ gaussOrth b A v := by
  unfold gaussOrth
  refine measureReal_mono (fun p hp j => (hp j).trans (h j))
end OPI
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
namespace OPI
lemma G3_mgf {ι : Type} (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (c : ℝ)
    (hbdd : ∀ᵐ y ∂μ, ∀ k, |y k| ≤ c) (k : ι) (hmean : ∫ y, y k ∂μ = 0)
    (l : ℝ) (hl : |l| * c ≤ 1) :
    Integrable (fun y : ι → ℝ => Real.exp (l * y k)) μ ∧
    ∫ y, Real.exp (l * y k) ∂μ ≤ Real.exp (l ^ 2 * ∫ y, (y k) ^ 2 ∂μ) := by
  have hm : Measurable (fun y : ι → ℝ => y k) := measurable_pi_apply k
  have hi1 : Integrable (fun y : ι → ℝ => y k) μ :=
    Integrable.of_bound hm.aestronglyMeasurable c (hbdd.mono fun y hy => by
      simpa [Real.norm_eq_abs] using hy k)
  have hi2 : Integrable (fun y : ι → ℝ => (y k) ^ 2) μ :=
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (c ^ 2) (hbdd.mono fun y hy => by
      have := hy k
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2)
  have hie : Integrable (fun y : ι → ℝ => Real.exp (l * y k)) μ :=
    Integrable.of_bound ((hm.const_mul l).exp).aestronglyMeasurable (Real.exp (|l| * c))
      (hbdd.mono fun y hy => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        calc l * y k ≤ |l * y k| := le_abs_self _
          _ = |l| * |y k| := abs_mul _ _
          _ ≤ |l| * c := mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _))
  refine ⟨hie, ?_⟩
  have hpt : ∀ᵐ y ∂μ, Real.exp (l * y k) ≤ 1 + l * y k + l ^ 2 * (y k) ^ 2 := by
    filter_upwards [hbdd] with y hy
    have h1 : |l * y k| ≤ 1 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _)) hl
    have := Real.abs_exp_sub_one_sub_id_le h1
    have h2 := (abs_le.mp this).2
    nlinarith
  have hint : ∫ y, Real.exp (l * y k) ∂μ ≤ ∫ y, (1 + l * y k + l ^ 2 * (y k) ^ 2) ∂μ :=
    integral_mono_ae hie (((integrable_const 1).add (hi1.const_mul l)).add (hi2.const_mul _)) hpt
  have heq : ∫ y, (1 + l * y k + l ^ 2 * (y k) ^ 2) ∂μ = 1 + l ^ 2 * ∫ y, (y k) ^ 2 ∂μ := by
    rw [integral_add (f := fun y : ι → ℝ => 1 + l * y k) (g := fun y => l ^ 2 * (y k) ^ 2)
      ((integrable_const 1).add (hi1.const_mul l)) (hi2.const_mul _),
      integral_add (f := fun _ : ι → ℝ => (1:ℝ)) (g := fun y => l * y k)
      (integrable_const 1) (hi1.const_mul l), integral_const_mul, integral_const_mul,
      hmean]
    simp
  rw [heq] at hint
  linarith [Real.add_one_le_exp (l ^ 2 * ∫ y, (y k) ^ 2 ∂μ)]
lemma G3_mgf_sum {ι : Type} (n : ℕ) (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (c v : ℝ)
    (hbdd : ∀ᵐ y ∂μ, ∀ k, |y k| ≤ c) (k : ι) (hmean : ∫ y, y k ∂μ = 0)
    (hv : (n : ℝ) * ∫ y, (y k) ^ 2 ∂μ ≤ v)
    (l : ℝ) (hl : |l| * c ≤ 1) :
    Integrable (fun Y : Fin n → ι → ℝ => Real.exp (l * ∑ i, Y i k))
      (Measure.pi fun _ : Fin n => μ) ∧
    ∫ Y, Real.exp (l * ∑ i, Y i k) ∂(Measure.pi fun _ : Fin n => μ) ≤ Real.exp (l ^ 2 * v) := by
  obtain ⟨hie, hle⟩ := G3_mgf μ c hbdd k hmean l hl
  have hfun : (fun Y : Fin n → ι → ℝ => Real.exp (l * ∑ i, Y i k)) =
      fun Y => ∏ i, (fun y : ι → ℝ => Real.exp (l * y k)) (Y i) := by
    funext Y
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hfun]
  refine ⟨Integrable.fintype_prod (f := fun (_ : Fin n) (y : ι → ℝ) => Real.exp (l * y k)) (fun _ => hie), ?_⟩
  rw [integral_fintype_prod_eq_pow (fun y : ι → ℝ => Real.exp (l * y k)), Fintype.card_fin]
  have h0 : 0 ≤ ∫ y, Real.exp (l * y k) ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
  calc (∫ y, Real.exp (l * y k) ∂μ) ^ n ≤ (Real.exp (l ^ 2 * ∫ y, (y k) ^ 2 ∂μ)) ^ n :=
        pow_le_pow_left₀ h0 hle n
    _ = Real.exp (n * (l ^ 2 * ∫ y, (y k) ^ 2 ∂μ)) := (Real.exp_nat_mul _ n).symm
    _ ≤ Real.exp (l ^ 2 * v) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg l]
lemma G3_main {ι : Type} [Fintype ι] [Nonempty ι] (n : ℕ)
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (c v : ℝ)
    (hbdd : ∀ᵐ y ∂μ, ∀ k, |y k| ≤ c) (hmean : ∀ k, ∫ y, y k ∂μ = 0)
    (hv : ∀ k, (n : ℝ) * ∫ y, (y k) ^ 2 ∂μ ≤ v) (l : ℝ) (hl0 : 0 < l) (hl : l * c ≤ 1) :
    l * ∫ Y, (⨆ k : ι, |∑ i : Fin n, Y i k|) ∂(Measure.pi fun _ : Fin n => μ) ≤
      Real.log (2 * Fintype.card ι) + l ^ 2 * v := by
  set P := Measure.pi fun _ : Fin n => μ
  set N : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  have hN : (0:ℝ) < N := by simp [N, Fintype.card_pos]
  set a := Real.log (2 * N) + l ^ 2 * v
  have hm := fun k => G3_mgf_sum n μ c v hbdd k (hmean k) (hv k) l (by rwa [abs_of_pos hl0])
  have hm' := fun k => G3_mgf_sum n μ c v hbdd k (hmean k) (hv k) (-l)
    (by rwa [abs_neg, abs_of_pos hl0])
  have hik : ∀ k, Integrable (fun Y : Fin n → ι → ℝ => Real.exp (l * ∑ i, Y i k)
      + Real.exp (-l * ∑ i, Y i k)) P := fun k => (hm k).1.add (hm' k).1
  have hsi : Integrable (fun Y : Fin n → ι → ℝ => ∑ k, (Real.exp (l * ∑ i, Y i k)
      + Real.exp (-l * ∑ i, Y i k))) P :=
    integrable_finsetSum _ fun k _ => hik k
  set g : (Fin n → ι → ℝ) → ℝ := fun Y => Real.exp (-a) * ∑ k, (Real.exp (l * ∑ i, Y i k)
      + Real.exp (-l * ∑ i, Y i k)) + (a - 1) with hg
  have hgi : Integrable g P := (hsi.const_mul _).add (integrable_const _)
  have hpt : ∀ Y, l * (⨆ k : ι, |∑ i : Fin n, Y i k|) ≤ g Y := by
    intro Y
    obtain ⟨k0, hk0⟩ := exists_eq_ciSup_of_finite (f := fun k => |∑ i : Fin n, Y i k|)
    rw [← hk0]
    set S := ∑ i : Fin n, Y i k0
    have h1 := Real.add_one_le_exp (l * |S| - a)
    have h2 : Real.exp (l * |S|) ≤ Real.exp (l * S) + Real.exp (-l * S) := by
      rcases abs_cases S with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [Real.exp_pos (-l * S)]
      · rw [h, show l * -S = -l * S by ring]; linarith [Real.exp_pos (l * S)]
    have h3 : Real.exp (l * S) + Real.exp (-l * S) ≤ ∑ k, (Real.exp (l * ∑ i, Y i k)
        + Real.exp (-l * ∑ i, Y i k)) :=
      Finset.single_le_sum (f := fun k => Real.exp (l * ∑ i, Y i k)
        + Real.exp (-l * ∑ i, Y i k)) (fun k _ => by positivity) (Finset.mem_univ k0)
    have h4 : Real.exp (l * |S| - a) = Real.exp (-a) * Real.exp (l * |S|) := by
      rw [← Real.exp_add]; ring_nf
    have := mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos (-a)).le
    simp only [hg]
    linarith
  have hnn : ∀ Y : Fin n → ι → ℝ, 0 ≤ l * (⨆ k : ι, |∑ i : Fin n, Y i k|) :=
    fun Y => mul_nonneg hl0.le (Real.iSup_nonneg fun _ => abs_nonneg _)
  have hI := integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) hgi
    (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at hI
  have hs : ∫ Y, ∑ k, (Real.exp (l * ∑ i, Y i k) + Real.exp (-l * ∑ i, Y i k)) ∂P ≤
      N * (2 * Real.exp (l ^ 2 * v)) := by
    rw [integral_finsetSum _ (fun k _ => hik k)]
    have : ∀ k ∈ Finset.univ, ∫ Y, (Real.exp (l * ∑ i, Y i k) + Real.exp (-l * ∑ i, Y i k)) ∂P
        ≤ 2 * Real.exp (l ^ 2 * v) := by
      intro k _
      rw [integral_add (hm k).1 (hm' k).1]
      have e1 := (hm k).2
      have e2 := (hm' k).2
      rw [neg_sq] at e2
      linarith
    calc _ ≤ ∑ k : ι, 2 * Real.exp (l ^ 2 * v) := Finset.sum_le_sum this
      _ = _ := by simp [N]
  have hea : Real.exp (-a) * (N * (2 * Real.exp (l ^ 2 * v))) = 1 := by
    have : N * (2 * Real.exp (l ^ 2 * v)) = Real.exp a := by
      simp only [a]; rw [Real.exp_add, Real.exp_log (by positivity)]; ring
    rw [this, ← Real.exp_add]; simp
  have hgint : ∫ Y, g Y ∂P ≤ a := by
    simp only [hg]
    rw [integral_add (hsi.const_mul _) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-a)).le
    linarith
  linarith
theorem bernstein_max : ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] [Nonempty ι] (n : ℕ)
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (c v : ℝ), 0 ≤ c → 0 ≤ v →
    (∀ᵐ y ∂μ, ∀ k, |y k| ≤ c) → (∀ k, ∫ y, y k ∂μ = 0) →
    (∀ k, (n : ℝ) * ∫ y, (y k) ^ 2 ∂μ ≤ v) →
    ∫ Y, (⨆ k : ι, |∑ i : Fin n, Y i k|) ∂(Measure.pi fun _ : Fin n => μ) ≤
      C * (Real.sqrt (v * Real.log (2 * Fintype.card ι)) + c * Real.log (2 * Fintype.card ι)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro ι _ _ n μ _ c v hc hv0 hbdd hmean hv
  have hN1 : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  set L := Real.log (2 * (Fintype.card ι : ℝ)) with hLdef
  have hL : 0 < L := Real.log_pos (by linarith)
  set q := Real.sqrt (v * L) with hqdef
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q ^ 2 = v * L := Real.sq_sqrt (by positivity)
  set I := ∫ Y, (⨆ k : ι, |∑ i : Fin n, Y i k|) ∂(Measure.pi fun _ : Fin n => μ)
  apply le_of_forall_pos_le_add
  intro e he
  have hδ : 0 < e / L := div_pos he hL
  set D := c + q / L + e / L with hD
  have hden : 0 < D := by have := div_nonneg hq0 hL.le; positivity
  set l := 1 / D
  have hl0 : 0 < l := by positivity
  have hlc : l * c ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hden]; linarith [div_nonneg hq0 hL.le]
  have key := G3_main n μ c v hbdd hmean hv l hl0 hlc
  have hI : I ≤ L * D + v / D := by
    have h1 : I ≤ (L + l ^ 2 * v) / l := by rw [le_div_iff₀ hl0]; linarith
    calc I ≤ (L + l ^ 2 * v) / l := h1
      _ = L * D + v / D := by simp only [l]; field_simp
  have hv' : v / D ≤ q := by
    rcases eq_or_lt_of_le hv0 with h | h
    · rw [← h]; simpa using hq0
    · have hqpos : 0 < q := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hden]
      have h2 : q * (q / L) = v := by
        rw [← mul_div_assoc, ← sq, hqq]; field_simp
      have h3 : 0 ≤ q * c := mul_nonneg hq0 hc
      have h4 : 0 ≤ q * (e / L) := mul_nonneg hq0 hδ.le
      have : q * D = q * c + q * (q / L) + q * (e / L) := by simp only [hD]; ring
      linarith
  have hLD : L * D = L * c + q + e := by simp only [hD]; field_simp
  nlinarith [mul_nonneg hc hL.le]
lemma G3_rep {d : ℕ} (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (r : Fin d → ℝ) :
    Measurable (fun z => μ.real (Set.Iic (r - z))) ∧
    (μ.prod ν).real {p | p.1 + p.2 ≤ r} = ∫ z, μ.real (Set.Iic (r - z)) ∂ν := by
  have hs : MeasurableSet {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 + p.2 ≤ r} :=
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
  have hpre : ∀ z, (fun x => (x, z)) ⁻¹' {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 + p.2 ≤ r}
      = Set.Iic (r - z) := by
    intro z; ext x; simp [le_sub_iff_add_le]
  have hmeas : Measurable fun z => μ (Set.Iic (r - z)) := by
    have := measurable_measure_prodMk_right (μ := μ) hs
    simp_rw [hpre] at this
    exact this
  refine ⟨hmeas.ennreal_toReal, ?_⟩
  rw [measureReal_def, Measure.prod_apply_symm hs]
  simp_rw [hpre]
  rw [← integral_toReal hmeas.aemeasurable (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]
  rfl
lemma G3_split {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν] (E : Set (Fin d → ℝ))
    (hE : MeasurableSet E) (α : ℝ) (hα : α ≤ ν.real E) (f : (Fin d → ℝ) → ℝ)
    (hf : Integrable f ν) (a ρ : ℝ) (hfa : ∀ z ∈ E, a ≤ f z) (hfρ : ∀ z, -ρ ≤ f z)
    (haρ : 0 ≤ a + ρ) : (a + ρ) * α - ρ ≤ ∫ z, f z ∂ν := by
  have h1 : ∫ z, E.indicator (fun _ => a + ρ) z ∂ν ≤ ∫ z, (f z + ρ) ∂ν := by
    apply integral_mono ((integrable_const (a + ρ)).indicator hE) (hf.add (integrable_const ρ))
    intro z
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]; show _ ≤ f z + ρ; linarith [hfa z hz]
    · rw [Set.indicator_of_notMem hz]; show _ ≤ f z + ρ; linarith [hfρ z]
  rw [integral_indicator_const _ hE, integral_add hf (integrable_const ρ)] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul] at h1
  nlinarith
lemma G3_alg (ρ δ τ γ α a : ℝ) (hα2 : 1 / 2 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (ha : ρ - δ - τ ≤ a)
    (h : 0 ≤ a + ρ → (a + ρ) * α - ρ ≤ γ) :
    ρ ≤ (γ + α * τ) / (2 * α - 1) + δ / (2 * α - 1) := by
  have h2 : 0 < 2 * α - 1 := by linarith
  rw [← add_div, le_div_iff₀ h2]
  by_cases hc : 0 ≤ a + ρ
  · have := h hc
    nlinarith
  · push Not at hc
    nlinarith
theorem smoothing_ineq {d : ℕ} (μX μY ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [IsProbabilityMeasure ν] (ε α γ τ : ℝ) (hε : 0 ≤ ε)
    (hα : α ≤ ν.real {z | ∀ j, |z j| ≤ ε}) (hα2 : 1 / 2 < α)
    (hγ : ∀ r : Fin d → ℝ, |(μX.prod ν).real {p | p.1 + p.2 ≤ r} - (μY.prod ν).real {p | p.1 + p.2 ≤ r}| ≤ γ)
    (hτ : ∀ r : Fin d → ℝ, μY.real (Set.Iic (fun j => r j + 2 * ε)) - μY.real (Set.Iic r) ≤ τ) :
    ∀ r : Fin d → ℝ, |μX.real (Set.Iic r) - μY.real (Set.Iic r)| ≤ (γ + α * τ) / (2 * α - 1) := by
  set D : (Fin d → ℝ) → ℝ := fun r => μX.real (Set.Iic r) - μY.real (Set.Iic r) with hD
  have hD1 : ∀ r, |D r| ≤ 1 := by
    intro r
    have := (measureReal_nonneg : 0 ≤ μX.real (Set.Iic r))
    have := (measureReal_nonneg : 0 ≤ μY.real (Set.Iic r))
    have := (measureReal_le_one : μX.real (Set.Iic r) ≤ 1)
    have := (measureReal_le_one : μY.real (Set.Iic r) ≤ 1)
    rw [abs_le]; constructor <;> simp only [hD] <;> linarith
  have hbdd : BddAbove (Set.range fun r => |D r|) := ⟨1, by rintro _ ⟨r, rfl⟩; exact hD1 r⟩
  set ρ := ⨆ r, |D r| with hρdef
  have hle : ∀ r, |D r| ≤ ρ := fun r => le_ciSup hbdd r
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hle 0)
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans (hγ 0)
  have hτ0 : 0 ≤ τ := by
    have h := hτ 0
    have : μY.real (Set.Iic (0 : Fin d → ℝ)) ≤ μY.real (Set.Iic (fun j => (0 : Fin d → ℝ) j + 2 * ε)) :=
      measureReal_mono (Set.Iic_subset_Iic.mpr fun j => by simp; linarith)
    linarith
  have hα1 : α ≤ 1 := hα.trans measureReal_le_one
  set E := {z : Fin d → ℝ | ∀ j, |z j| ≤ ε} with hEdef
  have hE : MeasurableSet E := by
    have : IsClosed E := by
      simp only [hEdef, Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le ((continuous_apply j).abs) continuous_const
    exact this.measurableSet
  have hfint : ∀ r' : Fin d → ℝ, Integrable (fun z => μX.real (Set.Iic (r' - z))
      - μY.real (Set.Iic (r' - z))) ν ∧
      ∫ z, (μX.real (Set.Iic (r' - z)) - μY.real (Set.Iic (r' - z))) ∂ν =
        (μX.prod ν).real {p | p.1 + p.2 ≤ r'} - (μY.prod ν).real {p | p.1 + p.2 ≤ r'} := by
    intro r'
    obtain ⟨mX, eX⟩ := G3_rep μX ν r'
    obtain ⟨mY, eY⟩ := G3_rep μY ν r'
    have iX : Integrable (fun z => μX.real (Set.Iic (r' - z))) ν :=
      Integrable.of_bound mX.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have iY : Integrable (fun z => μY.real (Set.Iic (r' - z))) ν :=
      Integrable.of_bound mY.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    exact ⟨iX.sub iY, by rw [integral_sub iX iY, eX, eY]⟩
  have hmain : ∀ δ : ℝ, 0 < δ → ρ ≤ (γ + α * τ) / (2 * α - 1) + δ / (2 * α - 1) := by
    intro δ hδ
    obtain ⟨r, hr⟩ := exists_lt_of_lt_ciSup (show ρ - δ < ρ by linarith)
    rcases le_or_gt 0 (D r) with hpos | hneg
    · 
      rw [abs_of_nonneg hpos] at hr
      apply G3_alg ρ δ τ γ α (D r - τ) hα2 hα1 hτ0 hγ0 hδ.le hρ0 (by linarith)
      intro haρ
      set r' : Fin d → ℝ := fun j => r j + ε
      obtain ⟨hi, heq⟩ := hfint r'
      have hfa : ∀ z ∈ E, D r - τ ≤ μX.real (Set.Iic (r' - z)) - μY.real (Set.Iic (r' - z)) := by
        intro z hz
        have h1 : μX.real (Set.Iic r) ≤ μX.real (Set.Iic (r' - z)) :=
          measureReal_mono (Set.Iic_subset_Iic.mpr fun j => by
            have := (abs_le.mp (hz j)); simp [r']; linarith)
        have h2 : μY.real (Set.Iic (r' - z)) ≤ μY.real (Set.Iic (fun j => r j + 2 * ε)) :=
          measureReal_mono (Set.Iic_subset_Iic.mpr fun j => by
            have := (abs_le.mp (hz j)); simp [r']; linarith)
        have h3 := hτ r
        simp only [hD]; linarith
      have hfρ : ∀ z, -ρ ≤ μX.real (Set.Iic (r' - z)) - μY.real (Set.Iic (r' - z)) := fun z =>
        (abs_le.mp ((hle (r' - z)))).1
      have := G3_split ν E hE α hα _ hi (D r - τ) ρ hfa hfρ haρ
      rw [heq] at this
      linarith [(abs_le.mp (hγ r')).2]
    · 
      rw [abs_of_neg hneg] at hr
      apply G3_alg ρ δ τ γ α (-D r - τ) hα2 hα1 hτ0 hγ0 hδ.le hρ0 (by linarith)
      intro haρ
      set r' : Fin d → ℝ := fun j => r j - ε
      obtain ⟨hi, heq⟩ := hfint r'
      have hfa : ∀ z ∈ E, -D r - τ ≤ -(μX.real (Set.Iic (r' - z)) - μY.real (Set.Iic (r' - z))) := by
        intro z hz
        have h1 : μX.real (Set.Iic (r' - z)) ≤ μX.real (Set.Iic r) :=
          measureReal_mono (Set.Iic_subset_Iic.mpr fun j => by
            have := (abs_le.mp (hz j)); simp [r']; linarith)
        have h2 : μY.real (Set.Iic (fun j => r j - 2 * ε)) ≤ μY.real (Set.Iic (r' - z)) :=
          measureReal_mono (Set.Iic_subset_Iic.mpr fun j => by
            have := (abs_le.mp (hz j)); simp [r']; linarith)
        have h3 := hτ (fun j => r j - 2 * ε)
        simp only [sub_add_cancel] at h3
        simp only [hD]; linarith
      have hfρ : ∀ z, -ρ ≤ -(μX.real (Set.Iic (r' - z)) - μY.real (Set.Iic (r' - z))) := fun z => by
        linarith [(abs_le.mp ((hle (r' - z)))).2]
      have hi' : Integrable (fun z => -(μX.real (Set.Iic (r' - z)) - μY.real (Set.Iic (r' - z)))) ν :=
        hi.neg
      have := G3_split ν E hE α hα _ hi' (-D r - τ) ρ hfa hfρ haρ
      rw [integral_neg, heq] at this
      linarith [(abs_le.mp (hγ r')).1]
  have hρB : ρ ≤ (γ + α * τ) / (2 * α - 1) := by
    have h2 : 0 < 2 * α - 1 := by linarith
    apply le_of_forall_pos_le_add
    intro e he
    have := hmain (e * (2 * α - 1)) (by positivity)
    rwa [mul_div_cancel_right₀ _ h2.ne'] at this
  intro r
  exact (hle r).trans hρB
end OPI
end


