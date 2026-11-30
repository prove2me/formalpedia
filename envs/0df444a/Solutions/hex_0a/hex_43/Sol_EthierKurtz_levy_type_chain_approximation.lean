-- Prove2me | solution 1 for EthierKurtz.levy_type_chain_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:05:07.003196+00:00
-- url     : https://prove2.me/submissions/0d8e564e-7cad-47dd-bfd8-32eec9a9306d

import Mathlib
import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem
import Theorems.hex_5c.hex_46.Thm_FunctionalInequalities_Analysis_locallyLipschitz_matrixEntries_sqrt_readable

-- ===== Solutions.EN.C2 =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace LevyEN

variable {d : ℕ}

/-- the Lévy weight `|y|²/(1+|y|²)` -/
noncomputable def wt (y : EuclideanSpace ℝ (Fin d)) : ℝ := ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)

lemma wt_nonneg (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ wt y := by unfold wt; positivity

/-- standard basis vector -/
noncomputable abbrev eb (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)

/-- second directional derivative `∂_v ∂_w u (x)` -/
noncomputable def p2 (u : EuclideanSpace ℝ (Fin d) → ℝ) (x v w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ u y w) x v

/-- uniform C² bounds with coordinate second partials -/
structure C2Bnd (u : EuclideanSpace ℝ (Fin d) → ℝ) (A0 A1 A2 : ℝ) : Prop where
  cd : ContDiff ℝ 2 u
  b0 : ∀ x, |u x| ≤ A0
  b1 : ∀ x, ‖fderiv ℝ u x‖ ≤ A1
  b2 : ∀ x i j, |p2 u x (eb i) (eb j)| ≤ A2
  a2 : 0 ≤ A2

lemma diff_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) : Differentiable ℝ u :=
  hu.differentiable (by norm_num)

lemma diff1_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (fderiv ℝ u) :=
  (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

lemma diffw_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (w : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun y => fderiv ℝ u y w) :=
  fun y => ((diff1_of_c2 hu) y).clm_apply (differentiableAt_const w)

lemma vec_expand (v : EuclideanSpace ℝ (Fin d)) : v = ∑ i, v i • eb i := by
  ext k; simp [eb, Pi.single_apply]

lemma d2_expand {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (x v w : EuclideanSpace ℝ (Fin d)) :
    p2 u x v w = ∑ i, ∑ j, v i * w j * p2 u x (eb i) (eb j) := by
  have hw : (fun y => fderiv ℝ u y w) = fun y => ∑ j, w j * fderiv ℝ u y (eb j) := by
    ext y
    conv_lhs => rw [vec_expand w]
    simp [map_sum, map_smul]
  have h1 : fderiv ℝ (fun y => ∑ j, w j * fderiv ℝ u y (eb j)) x =
      ∑ j, w j • fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x := by
    rw [fderiv_fun_sum (fun j _ => ((diffw_of_c2 hu (eb j)) x).const_mul (w j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_const_mul ((diffw_of_c2 hu (eb j)) x)]
  have h2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x v =
      ∑ i, v i * fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x (eb i) := by
    intro j
    conv_lhs => rw [vec_expand v]
    simp [map_sum, map_smul]
  unfold p2
  rw [hw, h1]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma sum_abs_le (v : EuclideanSpace ℝ (Fin d)) : ∑ i, |v i| ≤ d * ‖v‖ := by
  calc ∑ i, |v i| ≤ ∑ _i : Fin d, ‖v‖ := Finset.sum_le_sum fun i _ => by
        have := PiLp.norm_apply_le v i; rwa [Real.norm_eq_abs] at this
    _ = _ := by simp

namespace C2Bnd

variable {u : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ}

lemma diff (h : C2Bnd u A0 A1 A2) : Differentiable ℝ u := diff_of_c2 h.cd
lemma A0_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ A0 := (abs_nonneg _).trans (h.b0 0)
lemma A1_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ A1 := (norm_nonneg _).trans (h.b1 0)

lemma p2_bound (h : C2Bnd u A0 A1 A2) (x v w : EuclideanSpace ℝ (Fin d)) :
    |p2 u x v w| ≤ (d : ℝ) ^ 2 * A2 * ‖v‖ * ‖w‖ := by
  rw [d2_expand h.cd]
  have hA2 : ∀ i j, 0 ≤ A2 := fun i j => (abs_nonneg _).trans (h.b2 0 i j)
  calc |∑ i, ∑ j, v i * w j * p2 u x (eb i) (eb j)| ≤ ∑ i, ∑ j, |v i| * |w j| * A2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (h.b2 x i j) (by positivity)
    _ = (∑ i, |v i|) * (∑ j, |w j|) * A2 := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (d * ‖v‖) * (d * ‖w‖) * A2 := by
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd; simp
        · have := hA2 ⟨0, hd⟩ ⟨0, hd⟩
          refine mul_le_mul_of_nonneg_right (mul_le_mul (sum_abs_le v) (sum_abs_le w)
            (Finset.sum_nonneg fun i _ => abs_nonneg _) (by positivity)) this
    _ = _ := by ring

lemma A2'_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ (d : ℝ) ^ 2 * A2 := by
  have := h.a2; positivity

lemma taylor (h : C2Bnd u A0 A1 A2) (x y : EuclideanSpace ℝ (Fin d)) :
    |u (x + y) - u x - fderiv ℝ u x y| ≤ (d : ℝ) ^ 2 * A2 * ‖y‖ ^ 2 := by
  set K := (d : ℝ) ^ 2 * A2 * ‖y‖ ^ 2
  have hK : 0 ≤ K := mul_nonneg h.A2'_nonneg (sq_nonneg _)
  have du := h.diff
  have dq := diffw_of_c2 h.cd y
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • y) y s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const y).const_add x
  -- first derivative of the restriction
  have hψ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (x + s • y)) (fderiv ℝ u (x + s • y) y) s :=
    fun s => (du (x + s • y)).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hψ1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • y) y) (p2 u (x + s • y) y y) s :=
    fun s => by
      have := (dq (x + s • y)).hasFDerivAt.comp_hasDerivAt s (hline s)
      unfold p2; exact this
  have hb : ∀ s : ℝ, ‖p2 u (x + s • y) y y‖ ≤ K := fun s => by
    rw [Real.norm_eq_abs]; have := h.p2_bound (x + s • y) y y
    calc _ ≤ (d : ℝ) ^ 2 * A2 * ‖y‖ * ‖y‖ := this
      _ = K := by ring
  -- step 1: the derivative moves by at most K
  have step1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (x + s • y) y - fderiv ℝ u (x + (0 : ℝ) • y) y‖ ≤ K * (s - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hψ1 s).hasDerivWithinAt)
      (fun s _ => hb s)
  -- step 2
  have hF : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (x + s • y) - s * fderiv ℝ u x y)
      (fderiv ℝ u (x + s • y) y - fderiv ℝ u x y) s := fun s => by
    have := (hψ s).fun_sub ((hasDerivAt_id s).mul_const (fderiv ℝ u x y))
    simpa using this
  have step2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => u (x + s • y) - s * fderiv ℝ u x y) (C := K)
    (fun s _ => (hF s).hasDerivWithinAt) (fun s hs => by
      have := step1 s (Set.Ico_subset_Icc_self hs)
      simp only [zero_smul, add_zero, sub_zero] at this
      calc _ ≤ K * s := this
        _ ≤ K * 1 := mul_le_mul_of_nonneg_left hs.2.le hK
        _ = K := mul_one K) 1 (by simp)
  simp only [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero, mul_one] at step2
  rw [Real.norm_eq_abs] at step2
  calc _ = |u (x + y) - fderiv ℝ u x y - u x| := by ring_nf
    _ ≤ K := step2

/-- the jump integrand bound -/
lemma jump_bound (h : C2Bnd u A0 A1 A2) (x y : EuclideanSpace ℝ (Fin d)) :
    |u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| ≤
      (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * wt y := by
  have hA0 := h.A0_nonneg; have hA1 := h.A1_nonneg; have hA2 := h.A2'_nonneg
  have hd : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hDy : |fderiv ℝ u x y| ≤ A1 * ‖y‖ := by
    rw [← Real.norm_eq_abs]; exact ((fderiv ℝ u x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (h.b1 x) (norm_nonneg _))
  have hr := norm_nonneg y
  unfold wt
  rcases le_or_gt ‖y‖ 1 with h1 | h1
  · have e : u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2) =
        (u (x + y) - u x - fderiv ℝ u x y) + fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      field_simp; ring
    rw [e]
    have t1 := h.taylor x y
    have hw : ‖y‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      have hr2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith
      rw [mul_div_assoc', le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg ‖y‖)]
    have hw0 : 0 ≤ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by positivity
    have t2 : |fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))| ≤ A1 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_right (hDy.trans (by nlinarith)) hw0
    calc _ ≤ |u (x + y) - u x - fderiv ℝ u x y| + |fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))| :=
          abs_add_le _ _
      _ ≤ (d : ℝ) ^ 2 * A2 * (2 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))) + A1 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
          gcongr
          exact t1.trans (mul_le_mul_of_nonneg_left hw hA2)
      _ ≤ _ := by nlinarith
  · have hw : (1 : ℝ) / 2 ≤ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) hd]; nlinarith
    have t3 : |fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| ≤ A1 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
      nlinarith [sq_nonneg (‖y‖ - 1)]
    calc _ ≤ |u (x + y)| + |u x| + |fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| := by
          have := abs_sub (u (x + y) - u x) (fderiv ℝ u x y / (1 + ‖y‖ ^ 2))
          have := abs_sub (u (x + y)) (u x)
          linarith
      _ ≤ A0 + A0 + A1 := by gcongr <;> [exact h.b0 _; exact h.b0 _]
      _ ≤ _ := by nlinarith

end C2Bnd

end LevyEN

end

-- ===== Solutions.EN.Gen =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace LevyEN

variable {d : ℕ}

lemma C2Bnd_of_cs {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ A0 A1 A2, C2Bnd f A0 A1 A2 := by
  obtain ⟨B0, hB0⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨B1, hB1⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  have hij : ∀ i j : Fin d, ∃ B, ∀ x, ‖p2 f x (eb i) (eb j)‖ ≤ B := fun i j => by
    have hq : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (eb j)) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hc : Continuous (fun x => p2 f x (eb i) (eb j)) :=
      (hq.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs : HasCompactSupport (fun x => p2 f x (eb i) (eb j)) :=
      (hfc.fderiv_apply (𝕜 := ℝ) (eb j)).fderiv_apply (𝕜 := ℝ) (eb i)
    exact hs.exists_bound_of_continuous hc
  choose B hB using hij
  refine ⟨B0, B1, ∑ i, ∑ j, max (B i j) 0, ⟨hf.of_le (by norm_cast), fun x => ?_, fun x => hB1 x,
    fun x i j => ?_, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_max_right _ _⟩⟩
  · rw [← Real.norm_eq_abs]; exact hB0 x
  · rw [← Real.norm_eq_abs]
    refine (hB i j x).trans ((le_max_left _ (0:ℝ)).trans ?_)
    calc max (B i j) 0 ≤ ∑ j', max (B i j') 0 :=
          Finset.single_le_sum (f := fun j' => max (B i j') 0) (fun j' _ => le_max_right _ _) (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', max (B i' j') 0 := Finset.single_le_sum (f := fun i' => ∑ j', max (B i' j') 0)
          (fun i' _ => Finset.sum_nonneg fun j' _ => le_max_right _ _) (Finset.mem_univ i)

/-- the generator as a space-time function -/
noncomputable def Lop
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  EthierKurtz.levyTypeOperator a b ν f z.1 z.2

/-- the jump integrand -/
noncomputable def jint (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (x + y) - f x - fderiv ℝ f x y / (1 + ‖y‖ ^ 2)

lemma coord_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |(L (EuclideanSpace.single j 1)) i| ≤ ‖L‖ := by
  have h1 := PiLp.norm_apply_le (L (EuclideanSpace.single j 1)) i
  have h2 := L.le_opNorm (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h2
  rw [← Real.norm_eq_abs]
  exact h1.trans h2

section
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}

lemma Lop_bound_C2 {M Mν : ℝ} (hM : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hMν : ∀ z, |∫ y in Set.univ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ Mν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (h : C2Bnd f A0 A1 A2) :
    ∀ z, |Lop a b ν f z| ≤ (1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * A2) + A1 * M +
      (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * Mν := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0)).1
  have hMν0 : 0 ≤ Mν := (abs_nonneg _).trans (hMν (0, 0))
  have hA1 := h.A1_nonneg
  have hA2 := h.a2
  set Cj := 4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)
  have hCj : 0 ≤ Cj := by have := h.A0_nonneg; positivity
  intro z
  unfold Lop EthierKurtz.levyTypeOperator EthierKurtz.diffusionOperator
  have hjump : |∫ y, (f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) ∂(ν (z.1, z.2))| ≤ Cj * Mν := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hfinite (z.1, z.2)).const_mul Cj)
      (ae_of_all _ fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; have := h.jump_bound z.2 y; unfold wt at this; exact this
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hCj
      have := hMν (z.1, z.2); rw [setIntegral_univ] at this; exact (le_abs_self _).trans this
  have hdiff : |(1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a (z.1, z.2) (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1))|
      ≤ (1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * A2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul ((coord_le _ i j).trans (hM _).1) (h.b2 z.2 i j) (abs_nonneg _) hM0
  have hdrift : |fderiv ℝ f z.2 (b (z.1, z.2))| ≤ A1 * M := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f z.2).le_opNorm _).trans (mul_le_mul (h.b1 _) (hM _).2 (norm_nonneg _) hA1)
  calc _ ≤ |(1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a (z.1, z.2) (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1))|
        + |fderiv ℝ f z.2 (b (z.1, z.2))|
        + |∫ y, (f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) ∂(ν (z.1, z.2))| := by
          refine (abs_add_le _ _).trans ?_; gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

lemma Lop_bound (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ z, |Lop a b ν f z| ≤ C := by
  obtain ⟨M, hM⟩ := hbounded
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  obtain ⟨A0, A1, A2, h⟩ := C2Bnd_of_cs hf hfc
  have hb := Lop_bound_C2 (a := a) (b := b) hM hfinite hMν h
  exact ⟨_, (abs_nonneg _).trans (hb (0, 0)), hb⟩

/-- the weighted jump kernel `w(y) ν_z(dy)` -/
noncomputable def wk (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (ν z).withDensity (fun y => ((wt y).toNNReal : ℝ≥0∞))

lemma wk_apply (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    wk ν z s = ENNReal.ofReal (∫ y in s, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) := by
  rw [wk, withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal (hfinite z).integrableOn
    (ae_of_all _ fun y => by positivity)]
  rfl

lemma measurable_Lop (ha : Measurable a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Measurable (Lop a b ν f) := by
  -- the kernel
  let κ : ProbabilityTheory.Kernel (ℝ≥0 × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    ⟨wk ν, Measure.measurable_of_measurable_coe _ fun s hs => by
      simp_rw [wk_apply hfinite _ hs]
      exact ENNReal.measurable_ofReal.comp (hsetwise s hs).1.measurable⟩
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  have : ProbabilityTheory.IsFiniteKernel κ := ⟨⟨ENNReal.ofReal Mν, ENNReal.ofReal_lt_top, fun z => by
    show wk ν z Set.univ ≤ _
    rw [wk_apply hfinite z MeasurableSet.univ]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hMν z))⟩⟩
  have hD1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  set φ : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p => jint f p.1.2 p.2 / wt p.2
  have hφ : StronglyMeasurable φ := by
    refine Measurable.stronglyMeasurable ?_
    refine Measurable.div ?_ ?_
    · unfold jint
      refine Continuous.measurable ?_
      refine ((hf.continuous.comp (by fun_prop)).sub (hf.continuous.comp (by fun_prop))).sub ?_
      refine Continuous.div ?_ (by fun_prop) (fun p => by positivity)
      exact (hD1.comp (by fun_prop)).clm_apply (by fun_prop)
    · unfold wt; exact Continuous.measurable (Continuous.div (by fun_prop) (by fun_prop) (fun p => by positivity))
  have hJ : Measurable (fun z => ∫ y, φ (z, y) ∂(κ z)) :=
    (hφ.integral_kernel_prod_right').measurable
  have hJeq : ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), ∫ y, φ (z, y) ∂(κ z) =
      ∫ y, (f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) ∂(ν (z.1, z.2)) := by
    intro z
    show ∫ y, φ (z, y) ∂(wk ν z) = _
    rw [wk, integral_withDensity_eq_integral_smul (by unfold wt; fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [φ, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (wt_nonneg y)]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [jint]
    · have : wt y ≠ 0 := by unfold wt; positivity
      unfold jint
      field_simp
  -- diffusion part
  have hcoord : ∀ i j : Fin d, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      (a z (EuclideanSpace.single j 1)) i) := by
    intro i j
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (L (EuclideanSpace.single j 1)) i) := by fun_prop
    exact hc.measurable.comp ha
  have hD2 : ∀ v w, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun y => fderiv ℝ f y v) z.2 w) := by
    intro v w
    have hq : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp measurable_snd
  have hDb : Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fderiv ℝ f z.2 (b z)) := by
    have hc : Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) =>
        p.1 p.2) := by fun_prop
    exact hc.measurable.comp ((hD1.measurable.comp measurable_snd).prodMk hb)
  have e : Lop a b ν f = fun z => (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a z (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1)) +
      fderiv ℝ f z.2 (b z) + ∫ y, φ (z, y) ∂(κ z) := by
    funext z
    rw [hJeq]; rfl
  rw [e]
  refine ((measurable_const.mul ?_).add hDb).add hJ
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (hcoord i j).mul (hD2 _ _)

end

end LevyEN

end

-- ===== Solutions.EN.LCont =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace LevyEN

variable {d : ℕ}

lemma integrable_jint {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (h : C2Bnd u A0 A1 A2) (z) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => jint u x y) (ν z) := by
  refine Integrable.mono' ((hfinite z).const_mul (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2))) ?_
    (ae_of_all _ fun y => ?_)
  · have hc : Continuous u := h.cd.continuous
    unfold jint
    refine Continuous.aestronglyMeasurable ?_
    refine ((hc.comp (continuous_const.add continuous_id)).sub continuous_const).sub ?_
    exact Continuous.div ((fderiv ℝ u x).continuous) (by fun_prop) (fun y => by positivity)
  · rw [Real.norm_eq_abs]; have := h.jump_bound x y; unfold wt at this; exact this

/-- integrals of a bounded measurable function against a setwise continuous family of finite
measures depend continuously on the parameter -/
lemma continuous_integral_setwise {Z : Type*} [TopologicalSpace Z]
    (m : Z → Measure (EuclideanSpace ℝ (Fin d))) [∀ z, IsFiniteMeasure (m z)]
    (hc : ∀ s, MeasurableSet s → Continuous (fun z => (m z).real s)) (B : ℝ)
    (hB : ∀ z, (m z).real Set.univ ≤ B)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ : Measurable ψ) (C : ℝ) (hψb : ∀ y, |ψ y| ≤ C) :
    Continuous (fun z => ∫ y, ψ y ∂(m z)) := by
  set ψk : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k y => (⌊((k : ℝ) + 1) * ψ y⌋ : ℝ) / ((k : ℝ) + 1)
    with hψk
  have hk1 : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  have hdiff : ∀ k y, |ψ y - ψk k y| ≤ 1 / ((k : ℝ) + 1) := by
    intro k y
    have h1 := Int.floor_le (((k : ℝ) + 1) * ψ y)
    have h2 := Int.lt_floor_add_one (((k : ℝ) + 1) * ψ y)
    have e : ψ y - ψk k y = (((k : ℝ) + 1) * ψ y - ⌊((k : ℝ) + 1) * ψ y⌋) / ((k : ℝ) + 1) := by
      simp only [hψk]; field_simp
    rw [e, abs_div, abs_of_pos (hk1 k)]
    refine div_le_div_of_nonneg_right ?_ (hk1 k).le
    rw [abs_le]; constructor <;> linarith
  have hmk : ∀ k, Measurable (ψk k) := fun k => by
    have : Measurable (fun y => ⌊((k : ℝ) + 1) * ψ y⌋) := Int.measurable_floor.comp (measurable_const.mul hψ)
    exact (measurable_from_top.comp this).div_const _
  have hbk : ∀ k y, |ψk k y| ≤ C + 1 := fun k y => by
    have := hdiff k y
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (hk1 k)]; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    calc |ψk k y| = |ψ y - (ψ y - ψk k y)| := by ring_nf
      _ ≤ |ψ y| + |ψ y - ψk k y| := abs_sub _ _
      _ ≤ C + 1 := by linarith [hψb y]
  have hint : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ), Measurable g → (∀ y, |g y| ≤ K) →
      ∀ z, Integrable g (m z) := fun g K hg hgb z =>
    Integrable.of_bound (C := K) hg.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hgb y)
  -- each approximant integrates continuously
  have hck : ∀ k, Continuous (fun z => ∫ y, ψk k y ∂(m z)) := by
    intro k
    set N : ℕ := ⌈((k : ℝ) + 1) * |C| ⌉₊ + 1
    have hsum : ∀ y, ψk k y = ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (Set.indicator {y | ⌊((k : ℝ) + 1) * ψ y⌋ = j} (fun _ => (j : ℝ) / ((k : ℝ) + 1)) y) := by
      intro y
      have hmem : ⌊((k : ℝ) + 1) * ψ y⌋ ∈ Finset.Icc (-(N : ℤ)) N := by
        have hb := hψb y
        have hC : |((k : ℝ) + 1) * ψ y| ≤ ((k : ℝ) + 1) * |C| := by
          rw [abs_mul, abs_of_pos (hk1 k)]
          exact mul_le_mul_of_nonneg_left (hb.trans (le_abs_self C)) (hk1 k).le
        have hN : ((k : ℝ) + 1) * |C| ≤ (N : ℝ) := by
          have := Nat.le_ceil (((k : ℝ) + 1) * |C|)
          simp only [N]; push_cast; linarith
        rw [Finset.mem_Icc]
        constructor
        · rw [Int.le_floor]; push_cast
          linarith [neg_abs_le (((k : ℝ) + 1) * ψ y)]
        · rw [← Int.cast_le (R := ℝ)]
          exact (Int.floor_le _).trans ((le_abs_self _).trans (hC.trans hN))
      rw [Finset.sum_eq_single_of_mem _ hmem]
      · simp [Set.indicator, hψk]
      · intro j _ hj
        simp only [Set.indicator, Set.mem_ofPred_eq]
        rw [if_neg (fun h => hj h.symm)]
    have hmeas : ∀ j : ℤ, MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ⌊((k : ℝ) + 1) * ψ y⌋ = j} :=
      fun j => (Int.measurable_floor.comp (measurable_const.mul hψ)) (measurableSet_singleton j)
    have heq : (fun z => ∫ y, ψk k y ∂(m z)) = fun z => ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (j : ℝ) / ((k : ℝ) + 1) * (m z).real {y | ⌊((k : ℝ) + 1) * ψ y⌋ = j} := by
      funext z
      simp_rw [hsum]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_indicator_const _ (hmeas j), smul_eq_mul, mul_comm]
      · intro j _
        exact (integrable_const _).indicator (hmeas j)
    rw [heq]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hc _ (hmeas j))
  have hU : TendstoUniformly (fun k z => ∫ y, ψk k y ∂(m z)) (fun z => ∫ y, ψ y ∂(m z)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((max B 0 + 1) / ε)
    refine eventually_atTop.mpr ⟨K, fun k hk z => ?_⟩
    rw [Real.dist_eq, ← integral_sub (hint ψ C hψ hψb z) (hint _ (C + 1) (hmk k) (hbk k) z)]
    have hkK : (K : ℝ) ≤ k := by exact_mod_cast hk
    calc |∫ y, (ψ y - ψk k y) ∂(m z)| ≤ ∫ y, 1 / ((k : ℝ) + 1) ∂(m z) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun y => ?_)
          rw [Real.norm_eq_abs]; exact hdiff k y
      _ = (m z).real Set.univ * (1 / ((k : ℝ) + 1)) := by rw [integral_const, smul_eq_mul]
      _ ≤ max B 0 * (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right ((hB z).trans (le_max_left _ _)) (by positivity)
      _ < ε := by
          rw [div_lt_iff₀ hε] at hK
          rw [mul_one_div, div_lt_iff₀ (hk1 k)]
          nlinarith [le_max_right B 0]
  exact hU.continuous (Frequently.of_forall hck)


lemma fderiv_fderiv_apply_eq {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (z u w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => fderiv ℝ f y w) z u = fderiv ℝ (fderiv ℝ f) z u w := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd z) (differentiableAt_const w)]
  simp

/-- translation differences of a test function have small `C²` bounds -/
lemma c2_translate {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (ε : ℝ) (hε : 0 < ε) : ∃ η > 0, ∀ δ : EuclideanSpace ℝ (Fin d), ‖δ‖ < η →
      C2Bnd (fun w => f (w + δ) - f w) ε ε ε := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_cast)
  have hD1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hD2c : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hD2c.continuous_fderiv (by simp)
  have u0 := Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf.continuous) ε hε
  have u1 := Metric.uniformContinuous_iff.mp ((hfc.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous hD1) ε hε
  set G2 : EuclideanSpace ℝ (Fin d) → (Fin d × Fin d → ℝ) :=
    fun x ij => fderiv ℝ (fderiv ℝ f) x (eb ij.1) (eb ij.2) with hG2
  have hG2c : Continuous G2 := continuous_pi fun ij => (hD2.clm_apply continuous_const).clm_apply continuous_const
  have hG2s : HasCompactSupport G2 := by
    refine hfc.mono' ?_
    intro x hx
    by_contra hxs
    apply hx
    have h1 : x ∉ tsupport (fderiv ℝ f) := fun h => hxs (tsupport_fderiv_subset ℝ h)
    have h2 : x ∉ tsupport (fderiv ℝ (fderiv ℝ f)) := fun h => h1 (tsupport_fderiv_subset ℝ h)
    funext ij
    simp [hG2, image_eq_zero_of_notMem_tsupport h2]
  have u2 := Metric.uniformContinuous_iff.mp (hG2s.uniformContinuous_of_continuous hG2c) ε hε
  obtain ⟨η0, hη0, h0⟩ := u0
  obtain ⟨η1, hη1, h1⟩ := u1
  obtain ⟨η2, hη2, h2⟩ := u2
  refine ⟨min η0 (min η1 η2), by positivity, fun δ hδ => ?_⟩
  have hδ0 : ‖δ‖ < η0 := hδ.trans_le (min_le_left _ _)
  have hδ1 : ‖δ‖ < η1 := hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ2 : ‖δ‖ < η2 := hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdist : ∀ w, dist (w + δ) w < min η0 (min η1 η2) := fun w => by
    rw [dist_eq_norm, add_sub_cancel_left]; exact hδ
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hg1 : fderiv ℝ (fun w => f (w + δ) - f w) = fun w => fderiv ℝ f (w + δ) - fderiv ℝ f w := by
    funext w
    have hd1 : DifferentiableAt ℝ (fun w => f (w + δ)) w :=
      (hdiff (w + δ)).comp w (differentiableAt_id.add_const δ)
    rw [fderiv_fun_sub hd1 (hdiff w), fderiv_comp_add_right]
  have hDd : Differentiable ℝ (fderiv ℝ f) := hD2c.differentiable (by simp)
  have hg2 : fderiv ℝ (fderiv ℝ (fun w => f (w + δ) - f w)) =
      fun w => fderiv ℝ (fderiv ℝ f) (w + δ) - fderiv ℝ (fderiv ℝ f) w := by
    rw [hg1]; funext w
    have hd1 : DifferentiableAt ℝ (fun w => fderiv ℝ f (w + δ)) w :=
      (hDd (w + δ)).comp w (differentiableAt_id.add_const δ)
    rw [fderiv_fun_sub hd1 (hDd w), fderiv_comp_add_right (f := fderiv ℝ f)]
  have hgc : ContDiff ℝ 2 (fun w => f (w + δ) - f w) :=
    (hf2.comp (contDiff_id.add contDiff_const)).sub hf2
  refine ⟨hgc, fun w => ?_, fun w => ?_, fun w i j => ?_, hε.le⟩
  · have := h0 (hdist w |>.trans_le (min_le_left _ _)); rw [Real.dist_eq] at this; exact this.le
  · rw [hg1]
    have := h1 (hdist w |>.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [dist_eq_norm] at this; exact this.le
  · unfold p2
    rw [fderiv_fderiv_apply_eq hgc, hg2]
    have := h2 (hdist w |>.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hc := (dist_le_pi_dist (G2 (w + δ)) (G2 w) (i, j)).trans this.le
    rw [Real.dist_eq] at hc
    simpa [hG2] using hc

lemma jint_translate (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Differentiable ℝ f)
    (δ x y : EuclideanSpace ℝ (Fin d)) :
    jint (fun w => f (w + δ) - f w) x y = jint f (x + δ) y - jint f x y := by
  have hg1 : fderiv ℝ (fun w => f (w + δ) - f w) x = fderiv ℝ f (x + δ) - fderiv ℝ f x := by
    have hd1 : DifferentiableAt ℝ (fun w => f (w + δ)) x :=
      (hf (x + δ)).comp x (differentiableAt_id.add_const δ)
    rw [fderiv_fun_sub hd1 (hf x), fderiv_comp_add_right]
  unfold jint
  rw [hg1]
  simp only [ContinuousLinearMap.sub_apply]
  rw [add_right_comm x y δ]
  ring

/-- the weighted jump kernel integral representation -/
lemma integral_jint_eq_wk {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (z) :
    ∫ y, jint u x y / wt y ∂(wk ν z) = ∫ y, jint u x y ∂(ν z) := by
  rw [wk, integral_withDensity_eq_integral_smul (by unfold wt; fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (wt_nonneg y)]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [jint]
  · have : wt y ≠ 0 := by unfold wt; positivity
    field_simp

section
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}

/-- the jump part of the generator is jointly continuous -/
lemma continuous_jump
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ∫ y, jint f z.2 y ∂(ν z)) := by
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  have hMν0 : 0 ≤ Mν := (abs_nonneg _).trans (hMν (0, 0))
  have hwk : ∀ z s, MeasurableSet s → (wk ν z).real s = ∫ y in s, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z) :=
    fun z s hs => by
      rw [Measure.real, wk_apply hfinite z hs, ENNReal.toReal_ofReal]
      exact setIntegral_nonneg hs fun y _ => by positivity
  have : ∀ z, IsFiniteMeasure (wk ν z) := fun z => ⟨by
    rw [wk_apply hfinite z MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨A0, A1, A2, hC⟩ := C2Bnd_of_cs hf hfc
  set Cj := 4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hΦ : ∀ x0, Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ∫ y, jint f x0 y ∂(ν z)) := by
    intro x0
    have hψm : Measurable (fun y => jint f x0 y / wt y) := by
      have hD1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
      refine Measurable.div ?_ ?_
      · unfold jint
        refine Continuous.measurable ?_
        refine ((hf.continuous.comp (by fun_prop)).sub continuous_const).sub ?_
        exact Continuous.div ((fderiv ℝ f x0).continuous) (by fun_prop) (fun p => by positivity)
      · unfold wt; exact Continuous.measurable (Continuous.div (by fun_prop) (by fun_prop) (fun p => by positivity))
    have hψb : ∀ y, |jint f x0 y / wt y| ≤ Cj := fun y => by
      rcases eq_or_ne y 0 with rfl | hy
      · simp [jint, wt]; have := hC.A0_nonneg; have := hC.A1_nonneg; have := hC.A2'_nonneg; positivity
      · have hw : 0 < wt y := by unfold wt; positivity
        rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
        exact hC.jump_bound x0 y
    have := continuous_integral_setwise (wk ν) (fun s hs => by
        simp_rw [hwk _ s hs]; exact (hsetwise s hs).1) Mν
      (fun z => by rw [hwk z _ MeasurableSet.univ]; exact (le_abs_self _).trans (hMν z))
      _ hψm Cj hψb
    simp_rw [integral_jint_eq_wk] at this
    exact this
  rw [Metric.continuous_iff]
  intro z0 ε hε
  set K : ℝ := (4 + 3 + 2 * (d : ℝ) ^ 2) * (Mν + 1)
  have hK : 0 < K := by positivity
  obtain ⟨η1, hη1, hη1'⟩ := c2_translate hf hfc (ε / 2 / K) (by positivity)
  obtain ⟨η2, hη2, hη2'⟩ := Metric.continuous_iff.mp (hΦ z0.2) z0 (ε / 2) (by positivity)
  refine ⟨min η1 η2, by positivity, fun z hz => ?_⟩
  have hz1 : ‖z.2 - z0.2‖ < η1 := by
    have : dist z.2 z0.2 ≤ dist z z0 := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [← dist_eq_norm]; exact this.trans_lt (hz.trans_le (min_le_left _ _))
  have hz2 : dist z z0 < η2 := hz.trans_le (min_le_right _ _)
  have hB := hη1' (z.2 - z0.2) hz1
  have hrw : ∀ y, jint f z.2 y = jint f z0.2 y + jint (fun w => f (w + (z.2 - z0.2)) - f w) z0.2 y := by
    intro y; rw [jint_translate f hdiff, show z0.2 + (z.2 - z0.2) = z.2 by abel]; ring
  have hint1 := integrable_jint hfinite hC z z0.2
  have hint2 := integrable_jint hfinite hB z z0.2
  have e1 : ∫ y, jint f z.2 y ∂(ν z) = ∫ y, jint f z0.2 y ∂(ν z) +
      ∫ y, jint (fun w => f (w + (z.2 - z0.2)) - f w) z0.2 y ∂(ν z) := by
    simp_rw [hrw]; exact integral_add hint1 hint2
  have hsmall : |∫ y, jint (fun w => f (w + (z.2 - z0.2)) - f w) z0.2 y ∂(ν z)| ≤
      (4 + 3 + 2 * (d : ℝ) ^ 2) * (ε / 2 / K) * Mν := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hfinite z).const_mul ((4 + 3 + 2 * (d : ℝ) ^ 2) * (ε / 2 / K)))
      (ae_of_all _ fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      have := hB.jump_bound z0.2 y; unfold wt at this
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := hMν z; rw [setIntegral_univ] at this; exact (le_abs_self _).trans this
  have hK2 : (4 + 3 + 2 * (d : ℝ) ^ 2) * (ε / 2 / K) * Mν < ε / 2 := by
    have : (4 + 3 + 2 * (d : ℝ) ^ 2) * (ε / 2 / K) * Mν = ε / 2 * (Mν / (Mν + 1)) := by
      simp only [K]; field_simp
    rw [this]
    have : Mν / (Mν + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have h2 := hη2' z hz2
  rw [Real.dist_eq] at h2 ⊢
  rw [e1]
  calc |∫ y, jint f z0.2 y ∂(ν z) + ∫ y, jint (fun w => f (w + (z.2 - z0.2)) - f w) z0.2 y ∂(ν z) -
        ∫ y, jint f z0.2 y ∂(ν z0)| ≤ |∫ y, jint f z0.2 y ∂(ν z) - ∫ y, jint f z0.2 y ∂(ν z0)| +
        |∫ y, jint (fun w => f (w + (z.2 - z0.2)) - f w) z0.2 y ∂(ν z)| := by
          rw [show ∀ p q r : ℝ, p + q - r = (p - r) + q from fun p q r => by ring]
          exact abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h2 (hsmall.trans hK2.le)
    _ = ε := by ring

/-- the generator applied to a test function is jointly continuous -/
lemma continuous_Lop (ha : Continuous a) (hb : Continuous b)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Continuous (Lop a b ν f) := by
  have hD1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hJ := continuous_jump (ν := ν) hfinite hsetwise hf hfc
  have hD2 : ∀ v w, Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun y => fderiv ℝ f y v) z.2 w) := by
    intro v w
    have hq : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).comp continuous_snd
  have e : Lop a b ν f = fun z => (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a z (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1)) +
      fderiv ℝ f z.2 (b z) + ∫ y, jint f z.2 y ∂(ν z) := by
    funext z; rfl
  rw [e]
  refine ((continuous_const.mul ?_).add ?_).add hJ
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    refine Continuous.mul ?_ (hD2 _ _)
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (L (EuclideanSpace.single j 1)) i) := by fun_prop
    exact hc.comp ha
  · exact (hD1.comp continuous_snd).clm_apply hb

end

end LevyEN

end

-- ===== Solutions.ENC.Taylor2 =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace LevyENC
open LevyEN

variable {d : ℕ}

lemma p2_neg_left {f : EuclideanSpace ℝ (Fin d) → ℝ} (x v w : EuclideanSpace ℝ (Fin d)) :
    p2 f x (-v) w = -p2 f x v w := by
  unfold p2; exact map_neg _ _

/-- symmetric second difference -/
lemma second_diff {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (y v : EuclideanSpace ℝ (Fin d))
    {κ : ℝ} (hκ : ∀ s ∈ Icc (0 : ℝ) 1,
      |p2 f (y + s • v) v v + p2 f (y - s • v) v v - 2 * p2 f y v v| ≤ κ) :
    |f (y + v) + f (y - v) - 2 * f y - p2 f y v v| ≤ κ := by
  have du := diff_of_c2 hf
  have dq := diffw_of_c2 hf v
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => y + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add y
  have hline' : ∀ s : ℝ, HasDerivAt (fun s : ℝ => y - s • v) (-v) s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_sub y
  have hA : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (y + s • v)) (fderiv ℝ f (y + s • v) v) s :=
    fun s => (du (y + s • v)).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (y - s • v)) (-fderiv ℝ f (y - s • v) v) s :=
    fun s => by
      have := (du (y - s • v)).hasFDerivAt.comp_hasDerivAt s (hline' s)
      rw [map_neg] at this; exact this
  have hA1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ f (y + s • v) v) (p2 f (y + s • v) v v) s :=
    fun s => by
      have := (dq (y + s • v)).hasFDerivAt.comp_hasDerivAt s (hline s)
      unfold p2; exact this
  have hB1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ f (y - s • v) v) (-p2 f (y - s • v) v v) s :=
    fun s => by
      have := (dq (y - s • v)).hasFDerivAt.comp_hasDerivAt s (hline' s)
      rw [← p2_neg_left]; unfold p2; exact this
  set c := p2 f y v v
  -- first derivative
  have hφ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ f (y + s • v) v - fderiv ℝ f (y - s • v) v - 2 * s * c)
      (p2 f (y + s • v) v v + p2 f (y - s • v) v v - 2 * c) s := fun s => by
    have h3 : HasDerivAt (fun s : ℝ => 2 * s * c) (2 * c) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).mul_const c
    have := ((hA1 s).sub (hB1 s)).sub h3
    have e : p2 f (y + s • v) v v + p2 f (y - s • v) v v - 2 * c =
        p2 f (y + s • v) v v - -p2 f (y - s • v) v v - 2 * c := by ring
    rw [e]; exact this
  have step1 : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(fderiv ℝ f (y + s • v) v - fderiv ℝ f (y - s • v) v - 2 * s * c) -
        (fderiv ℝ f (y + (0 : ℝ) • v) v - fderiv ℝ f (y - (0 : ℝ) • v) v - 2 * 0 * c)‖ ≤ κ * (s - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hφ s).hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact hκ s (Ico_subset_Icc_self hs))
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ 0 ⟨le_rfl, zero_le_one⟩)
  have hψ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (y + s • v) + f (y - s • v) - 2 * f y - s ^ 2 * c)
      (fderiv ℝ f (y + s • v) v - fderiv ℝ f (y - s • v) v - 2 * s * c) s := fun s => by
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2 * c) (2 * s * c) s := by
      simpa using (hasDerivAt_pow 2 s).mul_const c
    have := (((hA s).add (hB s)).sub_const (2 * f y)).sub h3
    have e : fderiv ℝ f (y + s • v) v - fderiv ℝ f (y - s • v) v - 2 * s * c =
        fderiv ℝ f (y + s • v) v + -fderiv ℝ f (y - s • v) v - 2 * s * c := by ring
    rw [e]; exact this
  have step2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => f (y + s • v) + f (y - s • v) - 2 * f y - s ^ 2 * c) (C := κ)
    (fun s _ => (hψ s).hasDerivWithinAt) (fun s hs => by
      have := step1 s (Ico_subset_Icc_self hs)
      simp only [zero_smul, add_zero, sub_zero, mul_zero] at this
      rw [Real.norm_eq_abs] at this ⊢
      calc _ ≤ κ * s := by simpa using this
        _ ≤ κ * 1 := mul_le_mul_of_nonneg_left hs.2.le hκ0
        _ = κ := mul_one κ) 1 (by simp)
  simp only [one_smul, zero_smul, add_zero, sub_zero, one_pow, one_mul, mul_one, zero_pow two_ne_zero,
    zero_mul] at step2
  rw [Real.norm_eq_abs] at step2
  calc _ = |f (y + v) + f (y - v) - 2 * f y - c - (f y + f y - 2 * f y)| := by ring_nf
    _ ≤ κ := step2

/-- uniform modulus of the second derivative -/
lemma p2_modulus {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (ε : ℝ) (hε : 0 < ε) : ∃ r > 0, ∀ x x' : EuclideanSpace ℝ (Fin d), dist x x' < r →
      ∀ v w, |p2 f x' v w - p2 f x v w| ≤ ε * ‖v‖ * ‖w‖ := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hc : Continuous (fderiv ℝ (fderiv ℝ f)) := h1.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := (hfc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hu := hs.uniformContinuous_of_continuous hc
  obtain ⟨r, hr, hr'⟩ := (Metric.uniformContinuous_iff (α := EuclideanSpace ℝ (Fin d))
    (β := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (f := fderiv ℝ (fderiv ℝ f))).1 hu ε hε
  refine ⟨r, hr, fun x x' hxx' v w => ?_⟩
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_cast)
  unfold p2
  rw [fderiv_fderiv_apply_eq hf2, fderiv_fderiv_apply_eq hf2, ← ContinuousLinearMap.sub_apply,
    ← ContinuousLinearMap.sub_apply, ← Real.norm_eq_abs]
  have hd : ‖fderiv ℝ (fderiv ℝ f) x' - fderiv ℝ (fderiv ℝ f) x‖ ≤ ε := by
    have := hr' (dist_comm x x' ▸ hxx' : dist x' x < r)
    exact (dist_eq_norm (fderiv ℝ (fderiv ℝ f) x') (fderiv ℝ (fderiv ℝ f) x) ▸ this).le
  calc ‖(fderiv ℝ (fderiv ℝ f) x' - fderiv ℝ (fderiv ℝ f) x) v w‖
      ≤ ‖(fderiv ℝ (fderiv ℝ f) x' - fderiv ℝ (fderiv ℝ f) x) v‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ f) x' - fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ * ‖w‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ε * ‖v‖ * ‖w‖ := by gcongr

lemma lip_of_C2 {f : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (h : C2Bnd f A0 A1 A2)
    (x v : EuclideanSpace ℝ (Fin d)) : |f (x + v) - f x| ≤ A1 * ‖v‖ := by
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ) (f := f)
    (fun z _ => h.diff z) (fun z _ => h.b1 z) convex_univ (mem_univ x) (mem_univ (x + v))
  rw [Real.norm_eq_abs, add_sub_cancel_left] at this
  exact this

lemma coord_eq_inner (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) : v k = ⟪v, eb k⟫ := by
  simp [eb, EuclideanSpace.inner_single_right]

/-- the trace identity `Σ_i D²f(σ e_i, σ e_i) = Σ_{k,l} (σσ e_l)_k ∂_k ∂_l f` -/
lemma quad_trace {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hsym : ∀ u w, ⟪σ u, w⟫ = ⟪u, σ w⟫) :
    ∑ i, p2 f x (σ (eb i)) (σ (eb i)) =
      ∑ k, ∑ l, (σ (σ (eb l))) k * p2 f x (eb k) (eb l) := by
  simp_rw [d2_expand hf x (σ (eb _)) (σ (eb _))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have e : ∀ i m, (σ (eb i)) m = (σ (eb m)) i := fun i m => by
    rw [coord_eq_inner, coord_eq_inner, hsym, real_inner_comm]
  simp_rw [e]
  rw [coord_eq_inner, hsym, real_inner_comm]
  conv_rhs => rw [vec_expand (σ (eb l)), vec_expand (σ (eb k))]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, eb,
    EuclideanSpace.inner_single_right]
  simp [Finset.sum_ite_eq, mul_comm]

end LevyENC

end

-- ===== Solutions.ENC.Jump =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LevyENC
open LevyEN

variable {d : ℕ} {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}

lemma measurableSet_big (ρ : ℝ) : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ρ < ‖y‖} :=
  measurableSet_lt measurable_const measurable_norm

/-- the big jumps -/
noncomputable def nur (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (ν z).restrict {y | ρ < ‖y‖}

lemma wt_ge {ρ : ℝ} (hρ : 0 < ρ) {y : EuclideanSpace ℝ (Fin d)} (hy : ρ < ‖y‖) :
    ρ ^ 2 / (1 + ρ ^ 2) ≤ wt y := by
  unfold wt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ρ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
  nlinarith

lemma wt_pos {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) : 0 < wt y := by
  unfold wt; have := norm_pos_iff.2 hy; positivity

section
variable (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
include hfinite hsetwise

/-- the weighted kernel -/
noncomputable def wkK : Kernel (ℝ≥0 × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ⟨wk ν, Measure.measurable_of_measurable_coe _ fun s hs => by
      simp_rw [wk_apply hfinite _ hs]
      exact ENNReal.measurable_ofReal.comp (hsetwise s hs).1.measurable⟩

lemma nur_univ_le {Mν : ℝ} (hMν : ∀ z, |∫ y in Set.univ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ Mν)
    {ρ : ℝ} (hρ : 0 < ρ) (z) :
    nur ν ρ z Set.univ ≤ ENNReal.ofReal (Mν * (1 + ρ ^ 2) / ρ ^ 2) := by
  set c : ℝ := ρ ^ 2 / (1 + ρ ^ 2)
  have hc : 0 < c := by positivity
  have h1 : ENNReal.ofReal c * nur ν ρ z Set.univ ≤ ENNReal.ofReal Mν := by
    calc ENNReal.ofReal c * nur ν ρ z Set.univ = ∫⁻ _, ENNReal.ofReal c ∂(nur ν ρ z) := by
          rw [lintegral_const]
      _ ≤ ∫⁻ y, ENNReal.ofReal (wt y) ∂(nur ν ρ z) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (measurableSet_big ρ)] with y hy
          exact ENNReal.ofReal_le_ofReal (wt_ge hρ hy)
      _ = ENNReal.ofReal (∫ y, wt y ∂(nur ν ρ z)) := by
          exact (ofReal_integral_eq_lintegral_ofReal (f := wt) ((hfinite z).restrict)
            (ae_of_all _ fun y => wt_nonneg y)).symm
      _ ≤ ENNReal.ofReal Mν := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : ∫ y, wt y ∂(nur ν ρ z) ≤ ∫ y in Set.univ, wt y ∂(ν z) := by
            rw [setIntegral_univ]
            exact setIntegral_le_integral (hfinite z) (ae_of_all _ fun y => wt_nonneg y)
          exact h2.trans ((le_abs_self _).trans (hMν z))
  have e : Mν * (1 + ρ ^ 2) / ρ ^ 2 = Mν / c := by simp only [c]; field_simp
  rw [e, ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hc))
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h1

lemma nur_finite (ρ : ℝ) (hρ : 0 < ρ) (z) : IsFiniteMeasure (nur ν ρ z) := by
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  exact ⟨(nur_univ_le hfinite hsetwise hMν hρ z).trans_lt ENNReal.ofReal_lt_top⟩

lemma measurable_nur (ρ : ℝ) (hρ : 0 < ρ) : Measurable (nur ν ρ) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  set g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    (S ∩ {y | ρ < ‖y‖}).indicator (fun y => (((wt y).toNNReal : ℝ≥0) : ℝ≥0∞)⁻¹)
  have hg : Measurable g := by
    refine Measurable.indicator ?_ (hS.inter (measurableSet_big ρ))
    refine Measurable.inv ?_
    unfold wt
    exact measurable_coe_nnreal_ennreal.comp (Measurable.real_toNNReal (by fun_prop))
  have e : ∀ z, nur ν ρ z S = ∫⁻ y, g y ∂(wkK hfinite hsetwise z) := by
    intro z
    show nur ν ρ z S = ∫⁻ y, g y ∂(wk ν z)
    rw [wk, lintegral_withDensity_eq_lintegral_mul _ (by
      unfold wt; exact measurable_coe_nnreal_ennreal.comp (Measurable.real_toNNReal (by fun_prop))) hg]
    have e2 : ((fun y => (((wt y).toNNReal : ℝ≥0) : ℝ≥0∞)) * g) =
        (S ∩ {y | ρ < ‖y‖}).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext y
      simp only [Pi.mul_apply, g]
      by_cases hy : y ∈ S ∩ {y | ρ < ‖y‖}
      · rw [indicator_of_mem hy, indicator_of_mem hy]
        have hy0 : y ≠ 0 := by
          intro h0; have h2 := hy.2; simp only [mem_setOf_eq, h0, norm_zero] at h2; linarith
        have hw := wt_pos hy0
        refine ENNReal.mul_inv_cancel ?_ ENNReal.coe_ne_top
        simpa using hw
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
    rw [e2, lintegral_indicator_const (hS.inter (measurableSet_big ρ)), one_mul, nur,
      Measure.restrict_apply hS]
  simp_rw [e]
  exact hg.lintegral_kernel

/-- the big-jump kernel -/
noncomputable def nurK (ρ : ℝ) (hρ : 0 < ρ) : Kernel (ℝ≥0 × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ⟨nur ν ρ, measurable_nur hfinite hsetwise ρ hρ⟩

lemma nurK_finite (ρ : ℝ) (hρ : 0 < ρ) : IsFiniteKernel (nurK hfinite hsetwise ρ hρ) := by
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  exact ⟨⟨ENNReal.ofReal (Mν * (1 + ρ ^ 2) / ρ ^ 2), ENNReal.ofReal_lt_top,
    fun z => nur_univ_le hfinite hsetwise hMν hρ z⟩⟩

end

/-- jump intensity -/
noncomputable def lam (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ := (nur ν ρ z).real Set.univ

/-- compensator drift of the big jumps -/
noncomputable def mr (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ y, (1 + ‖y‖ ^ 2)⁻¹ • y ∂(nur ν ρ z)

/-- the one-step jump law -/
noncomputable def jmeas (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (ρ h : ℝ)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (1 - h * lam ν ρ z) • Measure.dirac 0 + ENNReal.ofReal h • nur ν ρ z

section
variable (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
include hfinite hsetwise

lemma lam_le {Mν : ℝ} (hMν : ∀ z, |∫ y in Set.univ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ Mν)
    {ρ : ℝ} (hρ : 0 < ρ) (z) : lam ν ρ z ≤ Mν * (1 + ρ ^ 2) / ρ ^ 2 := by
  have hM0 : 0 ≤ Mν := (abs_nonneg _).trans (hMν z)
  unfold lam
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (nur_univ_le hfinite hsetwise hMν hρ z)

lemma lam_nonneg (ρ : ℝ) (z) : 0 ≤ lam ν ρ z := measureReal_nonneg

lemma measurable_lam (ρ : ℝ) (hρ : 0 < ρ) : Measurable (lam ν ρ) :=
  ((nurK hfinite hsetwise ρ hρ).measurable_coe MeasurableSet.univ).ennreal_toReal

lemma measurable_mr (ρ : ℝ) (hρ : 0 < ρ) : Measurable (mr ν ρ) := by
  have := nurK_finite hfinite hsetwise ρ hρ
  have hf : StronglyMeasurable (fun p : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      (1 + ‖p.2‖ ^ 2)⁻¹ • p.2) := by
    refine Continuous.stronglyMeasurable ?_
    exact ((continuous_const.add ((continuous_norm.comp continuous_snd).pow 2)).inv₀
      (fun p => by show (1:ℝ) + ‖p.2‖ ^ 2 ≠ 0; positivity)).smul continuous_snd
  exact (hf.integral_kernel_prod_right' (κ := nurK hfinite hsetwise ρ hρ)).measurable

lemma norm_mr_le (ρ : ℝ) (hρ : 0 < ρ) (z) : ‖mr ν ρ z‖ ≤ lam ν ρ z := by
  have := nur_finite hfinite hsetwise ρ hρ z
  unfold mr lam
  have := norm_integral_le_of_norm_le_const (μ := nur ν ρ z)
    (f := fun y : EuclideanSpace ℝ (Fin d) => (1 + ‖y‖ ^ 2)⁻¹ • y) (C := 1) (ae_of_all _ fun y => by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y])
  simpa using this

lemma jmeas_prob {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h) (hlam : ∀ z, h * lam ν ρ z ≤ 1) (z) :
    IsProbabilityMeasure (jmeas ν ρ h z) := by
  have := nur_finite hfinite hsetwise ρ hρ z
  constructor
  simp only [jmeas, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  have e : nur ν ρ z Set.univ = ENNReal.ofReal (lam ν ρ z) := by
    rw [lam, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [e, ← ENNReal.ofReal_mul hh, ← ENNReal.ofReal_add (sub_nonneg.2 (hlam z))
    (mul_nonneg hh (lam_nonneg hfinite hsetwise ρ z))]
  simp

lemma measurable_jmeas (ρ h : ℝ) (hρ : 0 < ρ) : Measurable (jmeas ν ρ h) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp only [jmeas, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Measurable.add ?_ ?_
  · exact (ENNReal.measurable_ofReal.comp (measurable_const.sub
      (measurable_const.mul (measurable_lam hfinite hsetwise ρ hρ)))).mul measurable_const
  · exact measurable_const.mul ((nurK hfinite hsetwise ρ hρ).measurable_coe hS)

lemma exists_jump_sampler {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h) (hlam : ∀ z, h * lam ν ρ z ≤ 1) :
    ∃ Ψ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → unitInterval → EuclideanSpace ℝ (Fin d),
      Measurable (Function.uncurry Ψ) ∧ ∀ z (F : EuclideanSpace ℝ (Fin d) → ℝ), Measurable F →
        ∀ C : ℝ, (∀ x, |F x| ≤ C) →
          ∫ u, F (Ψ z u) = (1 - h * lam ν ρ z) * F 0 + h * ∫ y, F y ∂(nur ν ρ z) := by
  let K : Kernel (ℝ≥0 × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    ⟨jmeas ν ρ h, measurable_jmeas hfinite hsetwise ρ h hρ⟩
  haveI : IsMarkovKernel K := ⟨fun z => jmeas_prob hfinite hsetwise hρ hh hlam z⟩
  obtain ⟨Ψ, hΨm, hΨ⟩ := K.exists_measurable_map_eq_unitInterval
  refine ⟨Ψ, hΨm, fun z F hF C hC => ?_⟩
  have := nur_finite hfinite hsetwise ρ hρ z
  have hΨz : Measurable (Ψ z) := hΨm.comp (measurable_const.prodMk measurable_id)
  rw [← integral_map hΨz.aemeasurable hF.aestronglyMeasurable, hΨ z]
  show ∫ x, F x ∂(jmeas ν ρ h z) = _
  have hint : ∀ (m : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure m], Integrable F m :=
    fun m _ => Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hC x)
  rw [jmeas, integral_add_measure ((hint (Measure.dirac 0)).smul_measure ENNReal.ofReal_ne_top)
    ((hint _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal hh, ENNReal.toReal_ofReal (by linarith [hlam z])]
  simp [smul_eq_mul]

end

end LevyENC

end

-- ===== Solutions.ENC.OneStepZ =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace LevyENC
open LevyEN

variable {d : ℕ}

lemma p2_smul {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (x u : EuclideanSpace ℝ (Fin d))
    (c : ℝ) : p2 f x (c • u) (c • u) = c ^ 2 * p2 f x u u := by
  rw [d2_expand hf, d2_expand hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- the diffusion part of one step, unnormalized -/
lemma sum_diffusion {f : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (hC : C2Bnd f A0 A1 A2)
    (x w : EuclideanSpace ℝ (Fin d)) (vs : Fin d → EuclideanSpace ℝ (Fin d)) {ε r : ℝ} (hε : 0 ≤ ε)
    (hmod : ∀ x', dist x x' < r → ∀ v, |p2 f x' v v - p2 f x v v| ≤ ε * ‖v‖ * ‖v‖)
    (hsmall : ∀ i, ‖w‖ + ‖vs i‖ < r) (hw : ‖w‖ < r) :
    |∑ i, (f (x + w + vs i) + f (x + w - vs i)) - 2 * d * f x - 2 * d * fderiv ℝ f x w -
        ∑ i, p2 f x (vs i) (vs i)| ≤ 2 * d * ((d : ℝ) ^ 2 * A2 * ‖w‖ ^ 2) + 5 * ε * ∑ i, ‖vs i‖ ^ 2 := by
  set y := x + w
  have hdist : ∀ s : ℝ, ∀ i, s ∈ Icc (0 : ℝ) 1 → dist x (y + s • vs i) < r ∧ dist x (y - s • vs i) < r := by
    intro s i hs
    have hsv : ‖s • vs i‖ ≤ ‖vs i‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    constructor
    · rw [dist_eq_norm, show x - (y + s • vs i) = -(w + s • vs i) by simp only [y]; abel, norm_neg]
      exact lt_of_le_of_lt ((norm_add_le _ _).trans (by linarith)) (hsmall i)
    · rw [dist_eq_norm, show x - (y - s • vs i) = -(w - s • vs i) by simp only [y]; abel, norm_neg]
      exact lt_of_le_of_lt ((norm_sub_le _ _).trans (by linarith)) (hsmall i)
  have hxy : dist x y < r := by
    rw [dist_eq_norm, show x - y = -w by simp only [y]; abel, norm_neg]; exact hw
  have hi : ∀ i, |f (y + vs i) + f (y - vs i) - 2 * f y - p2 f x (vs i) (vs i)| ≤ 5 * ε * ‖vs i‖ ^ 2 := by
    intro i
    have hk := second_diff hC.cd y (vs i) (κ := 4 * ε * ‖vs i‖ ^ 2) (fun s hs => by
      obtain ⟨h1, h2⟩ := hdist s i hs
      have a1 := hmod _ h1 (vs i)
      have a2 := hmod _ h2 (vs i)
      have a3 := hmod _ hxy (vs i)
      calc _ = |(p2 f (y + s • vs i) (vs i) (vs i) - p2 f x (vs i) (vs i)) +
            (p2 f (y - s • vs i) (vs i) (vs i) - p2 f x (vs i) (vs i)) -
            2 * (p2 f y (vs i) (vs i) - p2 f x (vs i) (vs i))| := by ring_nf
        _ ≤ ε * ‖vs i‖ * ‖vs i‖ + ε * ‖vs i‖ * ‖vs i‖ + 2 * (ε * ‖vs i‖ * ‖vs i‖) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          gcongr
          exact (abs_add_le _ _).trans (add_le_add a1 a2)
        _ = 4 * ε * ‖vs i‖ ^ 2 := by ring)
    have a3 := hmod _ hxy (vs i)
    calc _ = |(f (y + vs i) + f (y - vs i) - 2 * f y - p2 f y (vs i) (vs i)) +
          (p2 f y (vs i) (vs i) - p2 f x (vs i) (vs i))| := by ring_nf
      _ ≤ 4 * ε * ‖vs i‖ ^ 2 + ε * ‖vs i‖ * ‖vs i‖ := (abs_add_le _ _).trans (add_le_add hk a3)
      _ = 5 * ε * ‖vs i‖ ^ 2 := by ring
  have ht := hC.taylor x w
  have e : ∑ i, (f (x + w + vs i) + f (x + w - vs i)) - 2 * d * f x - 2 * d * fderiv ℝ f x w -
      ∑ i, p2 f x (vs i) (vs i) =
      ∑ i, (f (y + vs i) + f (y - vs i) - 2 * f y - p2 f x (vs i) (vs i)) +
        2 * d * (f (x + w) - f x - fderiv ℝ f x w) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, y]
    ring
  rw [e]
  have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
  calc _ ≤ |∑ i, (f (y + vs i) + f (y - vs i) - 2 * f y - p2 f x (vs i) (vs i))| +
        |2 * d * (f (x + w) - f x - fderiv ℝ f x w)| := abs_add_le _ _
    _ ≤ ∑ i, 5 * ε * ‖vs i‖ ^ 2 + 2 * d * ((d : ℝ) ^ 2 * A2 * ‖w‖ ^ 2) := by
        gcongr
        · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hi i)
        · rw [abs_mul, abs_of_nonneg hd0]; gcongr
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- the jump part of one step -/
lemma sum_jump {ι : Type*} (s : Finset ι) {f : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ}
    (hC : C2Bnd f A0 A1 A2) (m : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure m]
    (x : EuclideanSpace ℝ (Fin d)) (D : ι → EuclideanSpace ℝ (Fin d)) {Dm h : ℝ} (hh : 0 ≤ h)
    (hD : ∀ p, ‖D p‖ ≤ Dm) :
    |∑ p ∈ s, ((1 - h * m.real univ) * f (x + D p) + h * ∫ y, f (x + D p + y) ∂m) -
      ∑ p ∈ s, f (x + D p) - s.card * (h * ∫ y, (f (x + y) - f x) ∂m)| ≤
      s.card * (2 * h * m.real univ * (A1 * Dm)) := by
  have hcont : Continuous f := hC.cd.continuous
  have hfb : ∀ v, |f v| ≤ A0 := hC.b0
  have hint : ∀ c : EuclideanSpace ℝ (Fin d), Integrable (fun y => f (c + y)) m := fun c =>
    Integrable.of_bound (hcont.comp (continuous_const.add continuous_id)).aestronglyMeasurable A0
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hfb _)
  have hA1 := hC.A1_nonneg
  have hlam0 : 0 ≤ m.real univ := measureReal_nonneg
  have hterm : ∀ p, |((1 - h * m.real univ) * f (x + D p) + h * ∫ y, f (x + D p + y) ∂m) -
      f (x + D p) - h * ∫ y, (f (x + y) - f x) ∂m| ≤ 2 * h * m.real univ * (A1 * Dm) := by
    intro p
    have e1 : ∫ y, (f (x + y) - f x) ∂m = ∫ y, f (x + y) ∂m - m.real univ * f x := by
      rw [integral_sub (hint x) (integrable_const _), integral_const, smul_eq_mul]
    have e2 : ∫ y, f (x + D p + y) ∂m - ∫ y, f (x + y) ∂m = ∫ y, (f (x + D p + y) - f (x + y)) ∂m :=
      (integral_sub (hint _) (hint _)).symm
    have b1 : |f (x + D p) - f x| ≤ A1 * Dm := (lip_of_C2 hC x (D p)).trans
      (mul_le_mul_of_nonneg_left (hD p) hA1)
    have b2 : |∫ y, (f (x + D p + y) - f (x + y)) ∂m| ≤ m.real univ * (A1 * Dm) := by
      have := norm_integral_le_of_norm_le_const (μ := m) (f := fun y => f (x + D p + y) - f (x + y))
        (C := A1 * Dm) (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, show x + D p + y = (x + y) + D p by abel]
          exact (lip_of_C2 hC (x + y) (D p)).trans (mul_le_mul_of_nonneg_left (hD p) hA1))
      rw [Real.norm_eq_abs] at this; linarith
    have e : ((1 - h * m.real univ) * f (x + D p) + h * ∫ y, f (x + D p + y) ∂m) -
        f (x + D p) - h * ∫ y, (f (x + y) - f x) ∂m =
        -(h * m.real univ) * (f (x + D p) - f x) + h * ∫ y, (f (x + D p + y) - f (x + y)) ∂m := by
      rw [e1, ← e2]; ring
    rw [e]
    calc _ ≤ |-(h * m.real univ) * (f (x + D p) - f x)| + |h * ∫ y, (f (x + D p + y) - f (x + y)) ∂m| :=
          abs_add_le _ _
      _ ≤ h * m.real univ * (A1 * Dm) + h * (m.real univ * (A1 * Dm)) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hh hlam0), abs_of_nonneg hh]
          gcongr
      _ = _ := by ring
  have e : ∑ p ∈ s, ((1 - h * m.real univ) * f (x + D p) + h * ∫ y, f (x + D p + y) ∂m) -
      ∑ p ∈ s, f (x + D p) - s.card * (h * ∫ y, (f (x + y) - f x) ∂m) =
      ∑ p ∈ s, (((1 - h * m.real univ) * f (x + D p) + h * ∫ y, f (x + D p + y) ∂m) -
        f (x + D p) - h * ∫ y, (f (x + y) - f x) ∂m) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [e]
  calc _ ≤ ∑ p ∈ s, 2 * h * m.real univ * (A1 * Dm) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hterm p)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end LevyENC

end

-- ===== Solutions.ENC.Gen2 =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace LevyENC
open LevyEN

variable {d : ℕ} {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}

/-- small-jump mass -/
noncomputable def epsr (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)

lemma compl_big (ρ : ℝ) : {y : EuclideanSpace ℝ (Fin d) | ρ < ‖y‖}ᶜ = closedBall 0 ρ := by
  ext y; simp

section
variable (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
include hfinite hsetwise

lemma dini_small {S : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d))} (hS : IsCompact S) (η : ℝ) (hη : 0 < η) :
    ∃ n0 : ℕ, ∀ n, n0 ≤ n → ∀ z ∈ S, epsr ν (1 / ((n : ℝ) + 1)) z ≤ η := by
  set F : ℕ → ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ := fun n z => epsr ν (1 / ((n : ℝ) + 1)) z
  have hcont : ∀ n, ContinuousOn (F n) S := fun n =>
    ((hsetwise _ measurableSet_closedBall).1).continuousOn
  have hballs : Antitone (fun n : ℕ => closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / ((n : ℝ) + 1))) := by
    intro m n hmn
    refine closedBall_subset_closedBall ?_
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hanti : ∀ z ∈ S, Antitone (fun n => F n z) := by
    intro z _ m n hmn
    simp only [F, epsr]
    exact setIntegral_mono_set (hfinite z).integrableOn (ae_of_all _ fun y => by positivity)
      (Eventually.of_forall (hballs hmn))
  have hlim : ∀ z ∈ S, Tendsto (fun n => F n z) atTop (𝓝 0) := by
    intro z _
    have := tendsto_setIntegral_of_antitone (μ := ν z)
      (f := fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))
      (fun n => measurableSet_closedBall) hballs ⟨0, (hfinite z).integrableOn⟩
    have hI : (⋂ n : ℕ, closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / ((n : ℝ) + 1))) = {0} := by
      ext y
      simp only [mem_iInter, mem_closedBall, dist_zero_right, mem_singleton_iff]
      constructor
      · intro h
        by_contra hy
        have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact absurd (h n) (not_le.2 hn)
      · rintro rfl n; simp; positivity
    rw [hI] at this
    have h0 : ∫ y in ({0} : Set (EuclideanSpace ℝ (Fin d))), ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
        rw [mem_singleton_iff.1 hy]; simp
    rw [h0] at this
    exact this
  have hU := Antitone.tendstoUniformlyOn_of_forall_tendsto hS hcont hanti continuousOn_const hlim
  obtain ⟨n0, hn0⟩ := (Metric.tendstoUniformlyOn_iff.1 hU η hη).exists_forall_of_atTop
  refine ⟨n0, fun n hn z hz => ?_⟩
  have := hn0 n hn z hz
  rw [Real.dist_eq, zero_sub, abs_neg] at this
  exact (le_abs_self _).trans this.le

lemma jump_split {f : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (hC : C2Bnd f A0 A1 A2)
    {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, jint f x y ∂(ν z) = ∫ y, (f (x + y) - f x) ∂(nur ν ρ z) - fderiv ℝ f x (mr ν ρ z) +
      ∫ y in closedBall 0 ρ, jint f x y ∂(ν z) := by
  have := nur_finite hfinite hsetwise ρ hρ z
  have hint := integrable_jint hfinite hC z x
  rw [← integral_add_compl (measurableSet_big ρ) hint, compl_big]
  congr 1
  have hcont : Continuous f := hC.cd.continuous
  have hi1 : Integrable (fun y => f (x + y) - f x) (nur ν ρ z) :=
    Integrable.of_bound ((hcont.comp (continuous_const.add continuous_id)).sub
      continuous_const).aestronglyMeasurable (2 * A0) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        have := hC.b0 (x + y); have := hC.b0 x
        exact (abs_sub _ _).trans (by linarith))
  have hφ : Integrable (fun y : EuclideanSpace ℝ (Fin d) => (1 + ‖y‖ ^ 2)⁻¹ • y) (nur ν ρ z) :=
    Integrable.of_bound (((continuous_const.add (continuous_norm.pow 2)).inv₀
      (fun y => by show (1:ℝ) + ‖y‖ ^ 2 ≠ 0; positivity)).smul continuous_id).aestronglyMeasurable 1
      (ae_of_all _ fun y => by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y])
  have hi2 : Integrable (fun y => fderiv ℝ f x y / (1 + ‖y‖ ^ 2)) (nur ν ρ z) := by
    have := ((fderiv ℝ f x).integrable_comp hφ)
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [map_smul, smul_eq_mul]
    field_simp
  have e1 : fderiv ℝ f x (mr ν ρ z) = ∫ y, fderiv ℝ f x y / (1 + ‖y‖ ^ 2) ∂(nur ν ρ z) := by
    rw [mr, ← (fderiv ℝ f x).integral_comp_comm hφ]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [map_smul, smul_eq_mul]
    field_simp
  rw [e1, ← integral_sub hi1 hi2]
  rfl

lemma small_jump_bound {f : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (hC : C2Bnd f A0 A1 A2)
    (ρ : ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    |∫ y in closedBall 0 ρ, jint f x y ∂(ν z)| ≤ (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * epsr ν ρ z := by
  rw [← Real.norm_eq_abs, epsr, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hfinite z).integrableOn.const_mul _) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]; have := hC.jump_bound x y; unfold wt at this; exact this

end

lemma small_jump_zero {f : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ} (hρ1 : ρ ≤ 1)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ cthickening 1 (tsupport f)) :
    ∫ y in closedBall 0 ρ, jint f x y ∂(ν z) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  rw [mem_closedBall, dist_zero_right] at hy
  have hx0 : x ∉ tsupport f := fun h => hx (self_subset_cthickening _ h)
  have hxy : x + y ∉ tsupport f := fun h => hx (mem_cthickening_of_dist_le x (x + y) 1 _ h (by
    rw [dist_eq_norm, show x - (x + y) = -y by abel, norm_neg]; linarith))
  have h1 : f (x + y) = 0 := image_eq_zero_of_notMem_tsupport hxy
  have h2 : f x = 0 := image_eq_zero_of_notMem_tsupport hx0
  have h3 : fderiv ℝ f x = 0 := by
    by_contra hne
    exact hx0 (support_fderiv_subset (𝕜 := ℝ) hne)
  simp [jint, h1, h2, h3]

end LevyENC

end

-- ===== Solutions.ENC.Cond =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set

namespace LevyENC

lemma abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)
  simpa using this

lemma pi_update_mp {ι : Type*} [Fintype ι] [DecidableEq ι] {Ξ : Type*} [MeasurableSpace Ξ]
    (η : Measure Ξ) [IsProbabilityMeasure η] (i0 : ι) :
    MeasurePreserving (fun p : (ι → Ξ) × Ξ => Function.update p.1 i0 p.2)
      ((Measure.pi fun _ => η).prod η) (Measure.pi fun _ => η) := by
  refine ⟨measurable_update', ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have e : (fun p : (ι → Ξ) × Ξ => Function.update p.1 i0 p.2) ⁻¹' (Set.pi univ s) =
      (Set.pi univ (Function.update s i0 univ)) ×ˢ (s i0) := by
    ext ⟨ω, ξ⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h i0⟩
      by_cases hi : i = i0
      · subst hi; simp
      · have := h i; rw [Function.update_of_ne hi] at this; rw [Function.update_of_ne hi]; exact this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = i0
      · subst hi; simpa using h2
      · have := h1 i; rw [Function.update_of_ne hi] at this; rw [Function.update_of_ne hi]; exact this
  rw [e, Measure.prod_prod, Measure.pi_pi]
  have e2 : (fun i => η (Function.update s i0 univ i)) = Function.update (fun i => η (s i)) i0 1 := by
    funext i
    by_cases hi : i = i0
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [e2, Finset.prod_update_of_mem (Finset.mem_univ i0), one_mul,
    ← Finset.mul_prod_erase Finset.univ (fun i => η (s i)) (Finset.mem_univ i0), mul_comm]
  congr 1
  rw [Finset.sdiff_singleton_eq_erase]

/-- conditioning on one independent coordinate -/
lemma integral_update_bound {B Ξ : Type*} [MeasurableSpace B] [MeasurableSpace Ξ] {N : ℕ}
    (β : Measure B) [IsProbabilityMeasure β] (η : Measure Ξ) [IsProbabilityMeasure η] (k : Fin N)
    (Φ : B × (Fin N → Ξ) → Ξ → ℝ) (hΦm : Measurable (fun p : (B × (Fin N → Ξ)) × Ξ => Φ p.1 p.2))
    (C : ℝ) (hΦb : ∀ p ξ, |Φ p ξ| ≤ C)
    (hinv : ∀ b ω ξ' ξ, Φ (b, Function.update ω k ξ') ξ = Φ (b, ω) ξ)
    (e : ℝ) (he : ∀ p, |∫ ξ, Φ p ξ ∂η| ≤ e) :
    |∫ p, Φ p (p.2 k) ∂(β.prod (Measure.pi fun _ => η))| ≤ e := by
  let π : Measure (Fin N → Ξ) := Measure.pi fun _ => η
  have hF : Measurable (fun p : B × (Fin N → Ξ) => Φ p (p.2 k)) :=
    hΦm.comp (measurable_id.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hint : Integrable (fun p : B × (Fin N → Ξ) => Φ p (p.2 k)) (β.prod π) :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hΦb _ _)
  rw [integral_prod _ hint]
  refine abs_integral_le_of_abs_le β fun b => ?_
  have hU := pi_update_mp η k
  have hgm : Measurable (fun ω : Fin N → Ξ => Φ (b, ω) (ω k)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  show |∫ ω, Φ (b, ω) (ω k) ∂(Measure.pi fun _ => η)| ≤ e
  rw [← hU.map_eq, integral_map hU.measurable.aemeasurable hgm.aestronglyMeasurable]
  have e1 : ∀ q : (Fin N → Ξ) × Ξ, Φ (b, Function.update q.1 k q.2) (Function.update q.1 k q.2 k) =
      Φ (b, q.1) q.2 := fun q => by rw [Function.update_self, hinv]
  simp_rw [e1]
  have hm2 : Measurable (fun q : (Fin N → Ξ) × Ξ => Φ (b, q.1) q.2) :=
    hΦm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hint2 : Integrable (fun q : (Fin N → Ξ) × Ξ => Φ (b, q.1) q.2) (π.prod η) :=
    Integrable.of_bound hm2.aestronglyMeasurable C (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hΦb _ _)
  rw [integral_prod _ hint2]
  exact abs_integral_le_of_abs_le π fun ω => he (b, ω)

end LevyENC

end

-- ===== Solutions.ENC.OneStep =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace LevyENC
open LevyEN

variable {d : ℕ}

/-- the noise of one step -/
abbrev Nz (d : ℕ) := (Fin d × Bool) × (unitInterval × unitInterval)

noncomputable def etaN (d : ℕ) [NeZero d] : Measure (Nz d) :=
  (PMF.uniformOfFintype (Fin d × Bool)).toMeasure.prod (volume.prod volume)

instance [NeZero d] : IsProbabilityMeasure (etaN d) := by
  unfold etaN; infer_instance

lemma integral_unit_comp (g : ℝ → ℝ) (τ h : ℝ) (hh : 0 < h) :
    ∫ v : unitInterval, g (τ + h * (v : ℝ)) = h⁻¹ * ∫ u in τ..τ + h, g u := by
  rw [unitInterval.volume_def, integral_subtype_comap measurableSet_Icc (fun v => g (τ + h * v)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_mul _ hh.ne' τ]
  simp [smul_eq_mul]

lemma integral_etaN [NeZero d] (F : Nz d → ℝ) (hF : Measurable F) (C : ℝ) (hFb : ∀ ξ, |F ξ| ≤ C) :
    ∫ ξ, F ξ ∂(etaN d) = ∫ v : unitInterval, (1 / (2 * d) * ∑ p : Fin d × Bool, ∫ u : unitInterval, F (p, (v, u))) := by
  have hint : ∀ (m : Measure (Nz d)) [IsFiniteMeasure m], Integrable F m := fun m _ =>
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs]; exact hFb ξ)
  rw [etaN, integral_prod _ (hint _), PMF.integral_eq_sum]
  have hcard : (Fintype.card (Fin d × Bool) : ℝ) = 2 * d := by
    simp [Fintype.card_prod, Fintype.card_bool]; ring
  have hp : ∀ p, ((PMF.uniformOfFintype (Fin d × Bool)) p).toReal = 1 / (2 * d) := fun p => by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ← hcard]; simp
  simp_rw [hp, smul_eq_mul]
  have hFp : ∀ p, Integrable (fun q : unitInterval × unitInterval => F (p, q)) (volume.prod volume) := fun p =>
    Integrable.of_bound (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hFb _)
  simp_rw [integral_prod _ (hFp _)]
  rw [integral_const_mul, integral_finset_sum]
  · rw [Finset.mul_sum]
  · intro p _
    refine Integrable.of_bound ?_ C (ae_of_all _ fun v => ?_)
    · exact ((hF.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure unitInterval))).aestronglyMeasurable.congr (ae_of_all _ fun v => rfl)
    · rw [Real.norm_eq_abs]
      exact (abs_integral_le_of_abs_le volume fun u => hFb _)

/-- pure algebra combining the pieces -/
lemma combine_alg {Sj Sf fx Dw Pv Pa Pk Jb Db Dm Ib Lv h δ dd E1 E2 : ℝ} (hd : 0 < dd)
    (hDw : Dw = h * (Db - Dm)) (hPv : Pv = h * dd * (Pa + δ * Pk))
    (hL : Lv = 1 / 2 * Pa + Db + (Jb - Dm + Ib))
    (h1 : |Sj - Sf - 2 * dd * (h * Jb)| ≤ E1) (h2 : |Sf - 2 * dd * fx - 2 * dd * Dw - Pv| ≤ E2) :
    |1 / (2 * dd) * Sj - fx - h * Lv| ≤ E1 / (2 * dd) + E2 / (2 * dd) + |h| * (1 / 2 * |δ| * |Pk| + |Ib|) := by
  have e : 1 / (2 * dd) * Sj - fx - h * Lv = (Sj - Sf - 2 * dd * (h * Jb)) / (2 * dd) +
      (Sf - 2 * dd * fx - 2 * dd * Dw - Pv) / (2 * dd) + h * (1 / 2 * δ * Pk - Ib) := by
    rw [hDw, hPv, hL]; field_simp; ring
  rw [e]
  have h2d : 0 < 2 * dd := by positivity
  calc _ ≤ |(Sj - Sf - 2 * dd * (h * Jb)) / (2 * dd)| + |(Sf - 2 * dd * fx - 2 * dd * Dw - Pv) / (2 * dd)| +
        |h * (1 / 2 * δ * Pk - Ib)| := by
        refine (abs_add_le _ _).trans ?_; gcongr; exact abs_add_le _ _
    _ ≤ _ := by
        rw [abs_div, abs_div, abs_of_pos h2d, abs_mul]
        gcongr
        · exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul]; norm_num)

/-- the sign-scaled diffusion coefficient -/
noncomputable def sgnv (h : ℝ) (d : ℕ) (s : Bool) : ℝ := if s then Real.sqrt (h * d) else -Real.sqrt (h * d)

lemma abs_sgnv (h : ℝ) (d : ℕ) (s : Bool) : |sgnv h d s| = Real.sqrt (h * d) := by
  unfold sgnv; split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]

section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}

set_option maxHeartbeats 1000000 in
lemma per_z [NeZero d]
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (hC : C2Bnd f A0 A1 A2)
    {ρ h δ : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hδ : 0 ≤ δ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (hsym : ∀ u w, ⟪σ u, w⟫ = ⟪u, σ w⟫)
    (hsq : ∀ u, σ (σ u) = a z u + δ • u)
    (Ψ : unitInterval → EuclideanSpace ℝ (Fin d)) {Jb : ℝ}
    (hJb : |∫ y in closedBall 0 ρ, jint f z.2 y ∂(ν z)| ≤ Jb)
    (hΨ : ∀ F : EuclideanSpace ℝ (Fin d) → ℝ, Measurable F → ∀ C : ℝ, (∀ x, |F x| ≤ C) →
      ∫ u, F (Ψ u) = (1 - h * lam ν ρ z) * F 0 + h * ∫ y, F y ∂(nur ν ρ z))
    {Bσ Bβ ε r : ℝ} (hBσ : ∀ i, ‖σ (eb i)‖ ≤ Bσ) (hBβ : ‖b z - mr ν ρ z‖ ≤ Bβ) (hε : 0 ≤ ε)
    (hmod : ∀ x', dist z.2 x' < r → ∀ v, |p2 f x' v v - p2 f z.2 v v| ≤ ε * ‖v‖ * ‖v‖)
    (hsmall : h * Bβ + Real.sqrt (h * d) * Bσ < r) :
    |1 / (2 * d) * (∑ p : Fin d × Bool,
        ∫ u, f (z.2 + sgnv h d p.2 • σ (eb p.1) + h • (b z - mr ν ρ z) + Ψ u)) - f z.2 - h * Lop a b ν f z| ≤
      2 * h * lam ν ρ z * (A1 * (Real.sqrt (h * d) * Bσ + h * Bβ)) + (d : ℝ) ^ 2 * A2 * (h * Bβ) ^ 2 +
        5 / 2 * ε * h * d * Bσ ^ 2 +
        h * (1 / 2 * δ * (d * A2) + Jb) := by
  have := nur_finite hfinite hsetwise ρ hρ z
  have hd : (0 : ℝ) < d := by have := NeZero.pos d; exact_mod_cast this
  have hA1 := hC.A1_nonneg
  have hA2 := hC.a2
  set x := z.2 with hx
  set β := b z - mr ν ρ z with hβ
  set w := h • β with hw
  set c := Real.sqrt (h * d) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hBσ0 : 0 ≤ Bσ := (norm_nonneg _).trans (hBσ ⟨0, NeZero.pos d⟩)
  have hBβ0 : 0 ≤ Bβ := (norm_nonneg _).trans hBβ
  have hwn : ‖w‖ ≤ h * Bβ := by
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos hh]; exact mul_le_mul_of_nonneg_left hBβ hh.le
  set vs : Fin d → EuclideanSpace ℝ (Fin d) := fun i => c • σ (eb i) with hvs
  have hvsn : ∀ i, ‖vs i‖ ≤ c * Bσ := fun i => by
    simp only [hvs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left (hBσ i) hc0
  set D : Fin d × Bool → EuclideanSpace ℝ (Fin d) := fun p => sgnv h d p.2 • σ (eb p.1) + w with hD
  have hDn : ∀ p, ‖D p‖ ≤ c * Bσ + h * Bβ := fun p => by
    refine (norm_add_le _ _).trans (add_le_add ?_ hwn)
    rw [norm_smul, Real.norm_eq_abs, abs_sgnv]
    exact mul_le_mul_of_nonneg_left (hBσ _) hc0
  -- (1) the sampler
  have hS : ∀ p, ∫ u, f (x + sgnv h d p.2 • σ (eb p.1) + w + Ψ u) =
      (1 - h * lam ν ρ z) * f (x + D p) + h * ∫ y, f (x + D p + y) ∂(nur ν ρ z) := by
    intro p
    have hF := hΨ (fun y => f (x + D p + y)) (hC.cd.continuous.comp
      (continuous_const.add continuous_id)).measurable A0 (fun y => hC.b0 _)
    simp only [add_zero] at hF
    rw [← hF]
    congr 1; funext u; simp only [hD]; congr 1; abel
  -- (2) jump part
  have h1 := sum_jump (Finset.univ : Finset (Fin d × Bool)) hC (nur ν ρ z) x D hh.le hDn
  have hcard : ((Finset.univ : Finset (Fin d × Bool)).card : ℝ) = 2 * d := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]; ring
  rw [hcard] at h1
  -- (3) the diffusion sum
  have hSf : ∑ p : Fin d × Bool, f (x + D p) = ∑ i, (f (x + w + vs i) + f (x + w - vs i)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [hD, sgnv, if_true, if_false, hvs, neg_smul, Bool.false_eq_true]
    congr 1 <;> congr 1 <;> abel
  have h2 := sum_diffusion hC x w vs hε hmod (fun i => lt_of_le_of_lt (add_le_add hwn (hvsn i))
    (by linarith)) (lt_of_le_of_lt hwn (by nlinarith))
  rw [← hSf] at h2
  -- (5) the trace
  have hPv : ∑ i, p2 f x (vs i) (vs i) = h * d * (∑ k, ∑ l, (a z (eb l)) k * p2 f x (eb k) (eb l) +
      δ * ∑ k, p2 f x (eb k) (eb k)) := by
    simp only [hvs, p2_smul hC.cd]
    rw [← Finset.mul_sum, quad_trace hC.cd x σ hsym, hc, Real.sq_sqrt (by positivity)]
    congr 1
    simp only [hsq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp [eb]
    · intro l _ hlk; simp [eb, Ne.symm hlk]
    · simp
  -- (6) the drift
  have hDw : fderiv ℝ f x w = h * (fderiv ℝ f x (b z) - fderiv ℝ f x (mr ν ρ z)) := by
    rw [hw, map_smul, smul_eq_mul, hβ, map_sub]
  -- (7) the generator
  have hL : Lop a b ν f z = 1 / 2 * (∑ k, ∑ l, (a z (eb l)) k * p2 f x (eb k) (eb l)) +
      fderiv ℝ f x (b z) + (∫ y, (f (x + y) - f x) ∂(nur ν ρ z) - fderiv ℝ f x (mr ν ρ z) +
        ∫ y in closedBall 0 ρ, jint f x y ∂(ν z)) := by
    rw [← jump_split hfinite hsetwise hC hρ z x]
    rfl
  have hfin := combine_alg (Sj := ∑ p : Fin d × Bool, ((1 - h * lam ν ρ z) * f (x + D p) +
      h * ∫ y, f (x + D p + y) ∂(nur ν ρ z))) (dd := (d : ℝ)) hd hDw hPv hL h1 h2
  refine le_trans (le_of_eq ?_) (hfin.trans ?_)
  · exact congrArg (fun S => |1 / (2 * (d : ℝ)) * S - f x - h * Lop a b ν f z|)
      (Finset.sum_congr rfl fun p _ => hS p)
  -- (9) final arithmetic
  have hPk : |∑ k, p2 f x (eb k) (eb k)| ≤ d * A2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |p2 f x (eb k) (eb k)| ≤ ∑ _k : Fin d, A2 := Finset.sum_le_sum fun k _ => hC.b2 x k k
      _ = d * A2 := by simp
  have hlam0 : 0 ≤ lam ν ρ z := lam_nonneg hfinite hsetwise ρ z
  have hsum2 : ∑ i, ‖vs i‖ ^ 2 ≤ d * (c * Bσ) ^ 2 := by
    calc ∑ i, ‖vs i‖ ^ 2 ≤ ∑ _i : Fin d, (c * Bσ) ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hvsn i) 2
      _ = d * (c * Bσ) ^ 2 := by simp
  have hc2 : c ^ 2 = h * d := Real.sq_sqrt (by positivity)
  have e1 : (2 * d) * (2 * h * lam ν ρ z * (A1 * (c * Bσ + h * Bβ))) / (2 * d) =
      2 * h * lam ν ρ z * (A1 * (c * Bσ + h * Bβ)) := by field_simp
  have hlamdef : lam ν ρ z = (nur ν ρ z).real univ := rfl
  rw [← hlamdef, e1]
  have e2 : (2 * d * ((d : ℝ) ^ 2 * A2 * ‖w‖ ^ 2) + 5 * ε * ∑ i, ‖vs i‖ ^ 2) / (2 * d) ≤
      (d : ℝ) ^ 2 * A2 * (h * Bβ) ^ 2 + 5 / 2 * ε * h * d * Bσ ^ 2 := by
    have h2d : (2 * d : ℝ) ≠ 0 := by positivity
    rw [add_div, mul_div_cancel_left₀ _ h2d]
    have a1 : ‖w‖ ^ 2 ≤ (h * Bβ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
    have a3 : (c * Bσ) ^ 2 = h * d * Bσ ^ 2 := by rw [mul_pow, hc2]
    have a2 : (5 * ε * ∑ i, ‖vs i‖ ^ 2) / (2 * d) ≤ (5 * ε * (d * (h * d * Bσ ^ 2))) / (2 * d) := by
      gcongr; rw [← a3]; exact hsum2
    have a5 : 5 * ε * (d * (h * d * Bσ ^ 2)) / (2 * d) = 5 / 2 * ε * h * d * Bσ ^ 2 := by
      field_simp
    have a4 : (d : ℝ) ^ 2 * A2 * ‖w‖ ^ 2 ≤ (d : ℝ) ^ 2 * A2 * (h * Bβ) ^ 2 := by gcongr
    linarith
  rw [abs_of_pos hh, abs_of_nonneg hδ]
  have e3 : 1 / 2 * δ * |∑ k, p2 f x (eb k) (eb k)| + |∫ y in closedBall 0 ρ, jint f x y ∂(ν z)| ≤
      1 / 2 * δ * (d * A2) + Jb := by
    gcongr
  have := mul_le_mul_of_nonneg_left e3 hh.le
  linarith

/-- integrating the per-`z` bound over the random time -/
lemma one_step_bound [NeZero d] (hb : Measurable b) (ha : Measurable a)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {h : ℝ} (hh : 0 < h) (step : ℝ → EuclideanSpace ℝ (Fin d) → Nz d → EuclideanSpace ℝ (Fin d))
    (hstep : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × Nz d => step p.1 p.2.1 p.2.2))
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) {E0 : ℝ}
    (hq : ∀ v : unitInterval, |1 / (2 * d) * (∑ p : Fin d × Bool, ∫ u : unitInterval, f (step τ x (p, (v, u)))) -
      f x - h * Lop a b ν f ((τ + h * (v : ℝ)).toNNReal, x)| ≤ h * E0) :
    |∫ ξ, f (step τ x ξ) ∂(etaN d) - f x - ∫ u in τ..τ + h, Lop a b ν f (u.toNNReal, x)| ≤ h * E0 := by
  obtain ⟨A0, A1, A2, hC⟩ := C2Bnd_of_cs hf hfc
  obtain ⟨CG, -, hCG⟩ := Lop_bound (a := a) (b := b) (ν := ν) hbounded hfinite hsetwise hf hfc
  have hFm : Measurable (fun ξ : Nz d => f (step τ x ξ)) :=
    hf.continuous.measurable.comp (hstep.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  rw [integral_etaN _ hFm A0 (fun ξ => hC.b0 _)]
  have hLm : Measurable (Lop a b ν f) := measurable_Lop ha hb hbounded hfinite hsetwise hf
  have hGm : Measurable (fun v : unitInterval => Lop a b ν f ((τ + h * (v : ℝ)).toNNReal, x)) :=
    hLm.comp ((measurable_real_toNNReal.comp (measurable_const.add (measurable_const.mul
      measurable_subtype_coe))).prodMk measurable_const)
  have hGi : ∫ u in τ..τ + h, Lop a b ν f (u.toNNReal, x) =
      h * ∫ v : unitInterval, Lop a b ν f ((τ + h * (v : ℝ)).toNNReal, x) := by
    rw [integral_unit_comp (fun u => Lop a b ν f (u.toNNReal, x)) τ h hh]
    field_simp
  rw [hGi]
  set Q : unitInterval → ℝ := fun v =>
    1 / (2 * d) * ∑ p : Fin d × Bool, ∫ u : unitInterval, f (step τ x (p, (v, u)))
  have hQm : Measurable Q := by
    refine measurable_const.mul (Finset.measurable_sum _ fun p _ => ?_)
    have : Measurable (fun q : unitInterval × unitInterval => f (step τ x (p, q))) :=
      hFm.comp (measurable_const.prodMk measurable_id)
    exact (this.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure unitInterval))).measurable
  have hQb : ∀ v, |Q v| ≤ A0 := by
    intro v
    have hd : (0 : ℝ) < d := by have := NeZero.pos d; exact_mod_cast this
    simp only [Q]
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 1 / (2 * d) * |∑ p : Fin d × Bool, ∫ u : unitInterval, f (step τ x (p, (v, u)))|
        ≤ 1 / (2 * d) * ∑ _p : Fin d × Bool, A0 := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
            abs_integral_le_of_abs_le volume fun u => hC.b0 _)
      _ = A0 := by
          simp [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]; field_simp
  have hQi : Integrable Q volume := Integrable.of_bound hQm.aestronglyMeasurable A0
    (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hQb v)
  have hGint : Integrable (fun v : unitInterval => Lop a b ν f ((τ + h * (v : ℝ)).toNNReal, x)) volume :=
    Integrable.of_bound hGm.aestronglyMeasurable CG (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs]; exact hCG _)
  have e : (∫ v, Q v) - f x - h * ∫ v : unitInterval, Lop a b ν f ((τ + h * (v : ℝ)).toNNReal, x) =
      ∫ v, (Q v - f x - h * Lop a b ν f ((τ + h * (v : ℝ)).toNNReal, x)) := by
    have h1 := integral_sub (hQi.sub (integrable_const (f x))) (hGint.const_mul h)
    have h2 := integral_sub hQi (integrable_const (f x))
    simp only [Pi.sub_apply] at h1 h2
    rw [h1, h2, integral_const, integral_const_mul]
    simp [integral_const_mul]
  rw [e]
  exact abs_integral_le_of_abs_le volume hq

end

end LevyENC

end

-- ===== Solutions.ENC.Sqrt =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Topology Matrix
open scoped NNReal RealInnerProductSpace MatrixOrder

namespace LevyENC

variable {d : ℕ}

lemma continuous_of_matrixEntries {X : Type*} [TopologicalSpace X]
    {F : X → Matrix (Fin d) (Fin d) ℝ}
    (hF : Continuous fun x => FunctionalInequalities.Analysis.matrixEntries (F x)) : Continuous F := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have := (PiLp.continuous_apply 2 (fun _ : Fin d × Fin d => ℝ) (i, j)).comp hF
  exact this

lemma exists_sqrt_coeff {X : Type*} [PseudoMetricSpace X] (c : ℝ) (hc : 0 < c)
    (a : X → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (ha : LocallyLipschitz a)
    (hsym : ∀ z u v, ⟪a z u, v⟫ = ⟪u, a z v⟫)
    (hell : ∀ z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ ⟪θ, a z θ⟫) :
    ∃ σ : X → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d), Continuous σ ∧
      (∀ z u, σ z (σ z u) = a z u) ∧ (∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫) := by
  let T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  let Ma : X → Matrix (Fin d) (Fin d) ℝ := fun z => T.symm (a z)
  have hTa : ∀ z, T (Ma z) = a z := fun z => T.apply_symm_apply _
  have hadj : ∀ z, star (a z) = a z := fun z => by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ((ContinuousLinearMap.eq_adjoint_iff (a z) (a z)).mpr (hsym z)).symm
  have hHerm : ∀ z, (Ma z).IsHermitian := fun z => by
    show star (Ma z) = Ma z
    have : T (star (Ma z)) = T (Ma z) := by rw [map_star, hTa, hadj]
    exact T.injective this
  have hPD : ∀ z, (Ma z).PosDef := fun z => by
    refine PosDef.of_dotProduct_mulVec_pos (hHerm z) fun x hx => ?_
    have h1 := inner_toEuclideanCLM (Ma z) (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    rw [hTa] at h1
    have h2 := hell z (WithLp.toLp 2 x)
    have h3 : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
      intro h; apply hx; simpa using congrArg WithLp.ofLp h
    have h4 : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.mpr h3
    rw [star_trivial]
    have : 0 < c * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by positivity
    simp only at h1
    linarith
  have hLipM : LocallyLipschitz fun z => FunctionalInequalities.Analysis.matrixEntries (Ma z) := by
    have hL := (FunctionalInequalities.Analysis.operatorMatrixL
      (EuclideanSpace.basisFun (Fin d) ℝ)).lipschitz.locallyLipschitz.comp ha
    exact hL
  have hMc : Continuous Ma := continuous_of_matrixEntries hLipM.continuous
  have hS := FunctionalInequalities.Analysis.locallyLipschitz_matrixEntries_sqrt_readable Ma hMc hPD hLipM
  have hSc : Continuous fun z => CFC.sqrt (Ma z) := continuous_of_matrixEntries hS.continuous
  refine ⟨fun z => T (CFC.sqrt (Ma z)), ?_, ?_, ?_⟩
  · have hT : Continuous T := LinearMap.continuous_of_finiteDimensional T.toAlgEquiv.toLinearMap
    exact hT.comp hSc
  · intro z u
    have h0 : 0 ≤ Ma z := (hPD z).posSemidef.nonneg
    show (T (CFC.sqrt (Ma z)) * T (CFC.sqrt (Ma z))) u = a z u
    rw [← map_mul, CFC.sqrt_mul_sqrt_self (Ma z) h0, hTa]
  · intro z u w
    have hsa : star (T (CFC.sqrt (Ma z))) = T (CFC.sqrt (Ma z)) := by
      rw [← map_star, (CFC.sqrt_nonneg (Ma z)).isSelfAdjoint.star_eq]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hsa]

/-- measurable symmetric square root of `a + δ I` -/
lemma exists_sqrt_shift {Z : Type*} [MeasurableSpace Z]
    (a : Z → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (ha : Measurable a)
    (hsym : ∀ z u v, ⟪a z u, v⟫ = ⟪u, a z v⟫) (hpsd : ∀ z u, 0 ≤ ⟪u, a z u⟫)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ σ : Z → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d), Measurable σ ∧
      (∀ z u, σ z (σ z u) = a z u + δ • u) ∧ (∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫) := by
  let S : Set (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    {A | (∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) ∧ ∀ θ, δ * ‖θ‖ ^ 2 ≤ ⟪θ, A θ⟫}
  obtain ⟨σ0, hσc, hσsq, hσsym⟩ := exists_sqrt_coeff (X := S) δ hδ (fun A => A.1)
    (LipschitzWith.subtype_val S).locallyLipschitz (fun A => A.2.1) (fun A => A.2.2)
  have hmem : ∀ z, a z + δ • ContinuousLinearMap.id ℝ _ ∈ S := fun z => by
    refine ⟨fun u v => ?_, fun θ => ?_⟩
    · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, hsym]
      simp
    · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      linarith [hpsd z θ]
  refine ⟨fun z => σ0 ⟨_, hmem z⟩, ?_, fun z u => ?_, fun z u w => hσsym _ u w⟩
  · have hm : Measurable (fun z => (⟨_, hmem z⟩ : S)) :=
      (ha.add measurable_const).subtype_mk
    exact hσc.measurable.comp hm
  · rw [hσsq]; simp

lemma norm_sqrt_apply_sq {σ a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hsq : ∀ u, σ (σ u) = a u + δ • u) (hsym : ∀ u w, ⟪σ u, w⟫ = ⟪u, σ w⟫) (u) :
    ‖σ u‖ ^ 2 = ⟪u, a u⟫ + δ * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hsym, hsq, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq]

lemma norm_sqrt_apply_le {σ a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {δ M : ℝ}
    (hsq : ∀ u, σ (σ u) = a u + δ • u) (hsym : ∀ u w, ⟪σ u, w⟫ = ⟪u, σ w⟫) (ha : ‖a‖ ≤ M)
    (hδ : 0 ≤ δ) (u) : ‖σ u‖ ≤ Real.sqrt (M + δ) * ‖u‖ := by
  have h1 := norm_sqrt_apply_sq hsq hsym u
  have h2 : ⟪u, a u⟫ ≤ M * ‖u‖ ^ 2 := by
    calc ⟪u, a u⟫ ≤ ‖u‖ * ‖a u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (M * ‖u‖) := mul_le_mul_of_nonneg_left ((a.le_opNorm u).trans
          (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) (norm_nonneg _)
      _ = M * ‖u‖ ^ 2 := by ring
  rw [← Real.sqrt_sq (norm_nonneg (σ u)), ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul']
  · exact Real.sqrt_le_sqrt (by rw [h1]; nlinarith)
  · positivity

end LevyENC

end

-- ===== Solutions.ENC.Arith =====
section
set_option linter.unusedVariables false
open Filter

namespace LevyENC

lemma small_near_zero (F : ℝ → ℝ) (hF : Continuous F) (h0 : F 0 = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ q0 > 0, ∀ q, 0 < q → q ≤ q0 → F q < ε := by
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuous_iff.1 hF 0 ε hε
  refine ⟨δ / 2, by positivity, fun q hq hq0 => ?_⟩
  have := hδF q (by rw [Real.dist_eq, sub_zero, abs_of_pos hq]; linarith)
  rw [h0, Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans_lt this

lemma eventually_q (q0 : ℝ) (hq0 : 0 < q0) : ∃ n0 : ℕ, ∀ n, n0 ≤ n → 1 / ((n : ℝ) + 1) ≤ q0 := by
  refine ⟨⌈1 / q0⌉₊, fun n hn => ?_⟩
  have h1 : 1 / q0 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hq0] at h1
  nlinarith

lemma sqrt_h (c q D : ℝ) (hc : 0 ≤ c) : Real.sqrt (c * q ^ 8 * D) = q ^ 4 * Real.sqrt (c * D) := by
  rw [show c * q ^ 8 * D = (q ^ 4) ^ 2 * (c * D) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

/-- the polynomial part of the error -/
noncomputable def polyE (T c D M Mν A1 A2 Bσ CG q : ℝ) : ℝ :=
  (T + 2 * (c * q ^ 8)) * (2 * Mν * (1 + q ^ 2) * (A1 * (q ^ 2 * Real.sqrt (c * D) * Bσ + c * q ^ 6 * M +
    c * q ^ 4 * Mν * (1 + q ^ 2))) + D ^ 2 * A2 * c * (q ^ 4 * M + q ^ 2 * Mν * (1 + q ^ 2)) ^ 2 +
    1 / 2 * q * (D * A2)) + 2 * (c * q ^ 8) * CG

lemma polyE_cont (T c D M Mν A1 A2 Bσ CG : ℝ) : Continuous (polyE T c D M Mν A1 A2 Bσ CG) := by
  unfold polyE; fun_prop

lemma polyE_zero (T c D M Mν A1 A2 Bσ CG : ℝ) : polyE T c D M Mν A1 A2 Bσ CG 0 = 0 := by
  unfold polyE; simp

noncomputable def smallE (c D M Mν Bσ q : ℝ) : ℝ :=
  c * q ^ 8 * M + c * q ^ 6 * Mν * (1 + q ^ 2) + q ^ 4 * Real.sqrt (c * D) * Bσ

lemma smallE_cont (c D M Mν Bσ : ℝ) : Continuous (smallE c D M Mν Bσ) := by
  unfold smallE; fun_prop

lemma smallE_zero (c D M Mν Bσ : ℝ) : smallE c D M Mν Bσ 0 = 0 := by
  unfold smallE; simp

lemma smallE_eq (c D M Mν Bσ q : ℝ) (hc : 0 ≤ c) (hq : 0 < q) :
    c * q ^ 8 * (M + Mν * (1 + q ^ 2) / q ^ 2) + Real.sqrt (c * q ^ 8 * D) * Bσ = smallE c D M Mν Bσ q := by
  rw [sqrt_h c q D hc]; unfold smallE; field_simp

/-- the total error identity -/
lemma total_eq (T c D M Mν A1 A2 Bσ CG Cj κ q : ℝ) (hc : 0 < c) (hq : 0 < q) :
    (T / (c * q ^ 8) + 2) * ((c * q ^ 8) * (2 * (Mν * (1 + q ^ 2) / q ^ 2) *
        (A1 * (Real.sqrt (c * q ^ 8 * D) * Bσ + c * q ^ 8 * (M + Mν * (1 + q ^ 2) / q ^ 2))) +
      D ^ 2 * A2 * (c * q ^ 8) * (M + Mν * (1 + q ^ 2) / q ^ 2) ^ 2 + 5 / 2 * κ * D * Bσ ^ 2 +
      (1 / 2 * q * (D * A2) + Cj * κ))) + 2 * (c * q ^ 8) * CG =
    polyE T c D M Mν A1 A2 Bσ CG q + (T + 2 * (c * q ^ 8)) * (5 / 2 * D * Bσ ^ 2 + Cj) * κ := by
  rw [sqrt_h c q D hc.le]; unfold polyE; field_simp; ring

end LevyENC

end

-- ===== Solutions.ENC.Step =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace LevyENC
open LevyEN

variable {d : ℕ}
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}

/-- one step of the chain -/
noncomputable def stepF (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Ψ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → unitInterval → EuclideanSpace ℝ (Fin d)) (ρ h : ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ξ : Nz d) : EuclideanSpace ℝ (Fin d) :=
  x + sgnv h d ξ.1.2 • σ ((τ + h * (ξ.2.1 : ℝ)).toNNReal, x) (eb ξ.1.1) +
    h • (b ((τ + h * (ξ.2.1 : ℝ)).toNNReal, x) - mr ν ρ ((τ + h * (ξ.2.1 : ℝ)).toNNReal, x)) +
    Ψ ((τ + h * (ξ.2.1 : ℝ)).toNNReal, x) ξ.2.2

lemma measurable_stepF (hb : Measurable b)
    {σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hσ : Measurable σ) {Ψ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → unitInterval → EuclideanSpace ℝ (Fin d)}
    (hΨ : Measurable (Function.uncurry Ψ)) {ρ : ℝ} (hmr : Measurable (mr ν ρ)) (h : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × Nz d => stepF b ν σ Ψ ρ h p.1 p.2.1 p.2.2) := by
  have hz : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × Nz d =>
      ((p.1 + h * (p.2.2.2.1 : ℝ)).toNNReal, p.2.1)) :=
    (measurable_real_toNNReal.comp (measurable_fst.add (measurable_const.mul
      (measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        measurable_snd))))))).prodMk (measurable_fst.comp measurable_snd)
  have hev : Measurable (fun q : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) × Fin d =>
      q.1 (eb q.2)) :=
    measurable_from_prod_countable_left fun i => measurable_id.apply_continuousLinearMap (eb i)
  have h1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × Nz d =>
      σ ((p.1 + h * (p.2.2.2.1 : ℝ)).toNNReal, p.2.1) (eb p.2.2.1.1)) :=
    hev.comp ((hσ.comp hz).prodMk (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp
      measurable_snd))))
  have hs : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × Nz d => sgnv h d p.2.2.1.2) :=
    (measurable_of_countable (sgnv h d)).comp (measurable_snd.comp (measurable_fst.comp
      (measurable_snd.comp measurable_snd)))
  have h3 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × Nz d =>
      Ψ ((p.1 + h * (p.2.2.2.1 : ℝ)).toNNReal, p.2.1) p.2.2.2.2) :=
    hΨ.comp (hz.prodMk (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have h2 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × Nz d =>
      h • (b ((p.1 + h * (p.2.2.2.1 : ℝ)).toNNReal, p.2.1) - mr ν ρ ((p.1 + h * (p.2.2.2.1 : ℝ)).toNNReal, p.2.1))) :=
    ((hb.comp hz).sub (hmr.comp hz)).const_smul h
  have h0 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × Nz d =>
      sgnv h d p.2.2.1.2 • σ ((p.1 + h * (p.2.2.2.1 : ℝ)).toNNReal, p.2.1) (eb p.2.2.1.1)) := hs.smul h1
  have hx : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × Nz d => p.2.1) := measurable_fst.comp measurable_snd
  exact ((hx.add h0).add h2).add h3

lemma norm_eb (i : Fin d) : ‖(eb i : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  simp [eb]

set_option maxHeartbeats 1000000 in
/-- the one-step generator estimate for the concrete chain -/
lemma one_step_F [NeZero d] (hb : Measurable b) (ha : Measurable a)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {M Mν : ℝ} (hM : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hMν : ∀ z, |∫ y in Set.univ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ Mν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {A0 A1 A2 : ℝ} (hC : C2Bnd f A0 A1 A2)
    {q h : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    {σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hσm : Measurable σ) (hσsq : ∀ z u, σ z (σ z u) = a z u + q • u)
    (hσsym : ∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫)
    {Ψ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → unitInterval → EuclideanSpace ℝ (Fin d)}
    (hΨm : Measurable (Function.uncurry Ψ))
    (hΨ : ∀ z (F : EuclideanSpace ℝ (Fin d) → ℝ), Measurable F → ∀ C : ℝ, (∀ x, |F x| ≤ C) →
      ∫ u, F (Ψ z u) = (1 - h * lam ν q z) * F 0 + h * ∫ y, F y ∂(nur ν q z))
    {κ r : ℝ} (hκ : 0 ≤ κ)
    (hmod : ∀ x x' : EuclideanSpace ℝ (Fin d), dist x x' < r → ∀ v w, |p2 f x' v w - p2 f x v w| ≤ κ * ‖v‖ * ‖w‖)
    (hsmall : h * (M + Mν * (1 + q ^ 2) / q ^ 2) + Real.sqrt (h * d) * Real.sqrt (M + 1) < r)
    {T Jb : ℝ} (hT : 0 ≤ T) (hJ : ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), (z.1 : ℝ) ≤ T + 1 →
      |∫ y in closedBall 0 q, jint f z.2 y ∂(ν z)| ≤ Jb)
    (τ : ℝ) (hτ : τ ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    |∫ ξ, f (stepF b ν σ Ψ q h τ x ξ) ∂(etaN d) - f x - ∫ u in τ..τ + h, Lop a b ν f (u.toNNReal, x)| ≤
      h * (2 * (Mν * (1 + q ^ 2) / q ^ 2) * (A1 * (Real.sqrt (h * d) * Real.sqrt (M + 1) +
        h * (M + Mν * (1 + q ^ 2) / q ^ 2))) +
        (d : ℝ) ^ 2 * A2 * h * (M + Mν * (1 + q ^ 2) / q ^ 2) ^ 2 + 5 / 2 * κ * d * Real.sqrt (M + 1) ^ 2 +
        (1 / 2 * q * (d * A2) + Jb)) := by
  have hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M := ⟨M, hM⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0)).1
  have hMν0 : 0 ≤ Mν := (abs_nonneg _).trans (hMν (0, 0))
  set Λ := Mν * (1 + q ^ 2) / q ^ 2 with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set Bσ := Real.sqrt (M + 1) with hBσ
  set Bβ := M + Λ with hBβ
  have hBσ0 : 0 ≤ Bσ := Real.sqrt_nonneg _
  have hA1 := hC.A1_nonneg
  refine one_step_bound hb ha hbounded hfinite hsetwise hf hfc hh _
    (measurable_stepF hb hσm hΨm (measurable_mr hfinite hsetwise q hq) h) τ x (fun v => ?_)
  set z : ℝ≥0 × EuclideanSpace ℝ (Fin d) := ((τ + h * (v : ℝ)).toNNReal, x) with hz
  have hz1 : (z.1 : ℝ) ≤ T + 1 := by
    have hv1 : (v : ℝ) ≤ 1 := v.2.2
    have hv0 : (0 : ℝ) ≤ v := v.2.1
    have : τ + h * (v : ℝ) ≤ T + 1 := by nlinarith
    rcases le_total (τ + h * (v : ℝ)) 0 with h0 | h0
    · simp only [hz, Real.toNNReal_of_nonpos h0, NNReal.coe_zero]
      linarith
    · simp only [hz, Real.coe_toNNReal _ h0]; exact this
  have hBσi : ∀ i, ‖σ z (eb i)‖ ≤ Bσ := fun i => by
    have := norm_sqrt_apply_le (hσsq z) (hσsym z) (hM z).1 hq.le (eb i)
    rw [norm_eb, mul_one] at this
    exact this.trans (Real.sqrt_le_sqrt (by linarith))
  have hlam := lam_le hfinite hsetwise hMν hq z
  have hBβz : ‖b z - mr ν q z‖ ≤ Bβ :=
    (norm_sub_le _ _).trans (add_le_add (hM z).2 ((norm_mr_le hfinite hsetwise q hq z).trans hlam))
  have key := per_z hfinite hsetwise hC hq hh hq.le z (σ z) (hσsym z) (hσsq z) (Ψ z) (hJ z hz1) (hΨ z)
    hBσi hBβz hκ (fun x' hx' v => hmod z.2 x' hx' v v) hsmall
  refine key.trans ?_
  have hX : 0 ≤ A1 * (Real.sqrt (h * d) * Bσ + h * Bβ) := by positivity
  have h1 : 2 * h * lam ν q z * (A1 * (Real.sqrt (h * d) * Bσ + h * Bβ)) ≤
      2 * h * Λ * (A1 * (Real.sqrt (h * d) * Bσ + h * Bβ)) := by gcongr
  nlinarith [h1]

end LevyENC

end

-- ===== Solutions.ENC.ChainDef =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal

namespace LevyENC

abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {N : ℕ}

/-- the random offset in `[0,1)` -/
noncomputable def th (ω : (Eu d × ℝ) × (Fin N → Ξ)) : ℝ := Int.fract ω.1.2

/-- the `k`-th jump time minus one cell -/
noncomputable def tau (h : ℝ) (ω : (Eu d × ℝ) × (Fin N → Ξ)) (k : ℕ) : ℝ := h * ((k : ℝ) - th ω)

/-- the chain -/
noncomputable def Zc (h : ℝ) (step : ℝ → Eu d → Ξ → Eu d) : ℕ → (Eu d × ℝ) × (Fin N → Ξ) → Eu d
  | 0, ω => ω.1.1
  | k + 1, ω => if hk : k < N then step (tau h ω k) (Zc h step k ω) (ω.2 ⟨k, hk⟩) else Zc h step k ω

/-- the index of the chain at time `t` -/
noncomputable def idx (h : ℝ) (t : ℝ) (ω : (Eu d × ℝ) × (Fin N → Ξ)) : ℕ := min N ⌊t / h + th ω⌋₊

/-- the piecewise constant process -/
noncomputable def Xc (h : ℝ) (step : ℝ → Eu d → Ξ → Eu d) (t : ℝ≥0)
    (ω : (Eu d × ℝ) × (Fin N → Ξ)) : Eu d := Zc h step (idx h (t : ℝ) ω) ω

variable {h : ℝ} {step : ℝ → Eu d → Ξ → Eu d}

lemma th_nonneg (ω : (Eu d × ℝ) × (Fin N → Ξ)) : 0 ≤ th ω := Int.fract_nonneg _
lemma th_lt_one (ω : (Eu d × ℝ) × (Fin N → Ξ)) : th ω < 1 := Int.fract_lt_one _

lemma Zc_succ (k : ℕ) (hk : k < N) (ω : (Eu d × ℝ) × (Fin N → Ξ)) :
    Zc h step (k + 1) ω = step (tau h ω k) (Zc h step k ω) (ω.2 ⟨k, hk⟩) := by
  simp [Zc, hk]

lemma Zc_update (k : Fin N) (ξ' : Ξ) (b : Eu d × ℝ) (ω : Fin N → Ξ) :
    ∀ j, j ≤ (k : ℕ) → Zc h step j (b, Function.update ω k ξ') = Zc h step j (b, ω) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hjN : j < N := by omega
    rw [Zc_succ j hjN, Zc_succ j hjN, ih (by omega)]
    have hne : (⟨j, hjN⟩ : Fin N) ≠ k := Fin.ne_of_val_ne (by simp; omega)
    simp only [Function.update_of_ne hne]
    rfl

lemma measurable_th : Measurable (th : (Eu d × ℝ) × (Fin N → Ξ) → ℝ) :=
  measurable_fract.comp (measurable_snd.comp measurable_fst)

lemma measurable_tau (k : ℕ) : Measurable (fun ω : (Eu d × ℝ) × (Fin N → Ξ) => tau h ω k) :=
  measurable_const.mul (measurable_const.sub measurable_th)

lemma measurable_Zc (hstep : Measurable (fun p : ℝ × Eu d × Ξ => step p.1 p.2.1 p.2.2)) :
    ∀ j, Measurable (Zc h step j : (Eu d × ℝ) × (Fin N → Ξ) → Eu d) := by
  intro j
  induction j with
  | zero => exact measurable_fst.comp measurable_fst
  | succ j ih =>
    by_cases hj : j < N
    · have e : (Zc h step (j + 1) : (Eu d × ℝ) × (Fin N → Ξ) → Eu d) =
          fun ω => step (tau h ω j) (Zc h step j ω) (ω.2 ⟨j, hj⟩) := funext fun ω => Zc_succ j hj ω
      rw [e]
      exact hstep.comp ((measurable_tau j).prodMk (ih.prodMk
        ((measurable_pi_apply _).comp measurable_snd)))
    · have e : (Zc h step (j + 1) : (Eu d × ℝ) × (Fin N → Ξ) → Eu d) = Zc h step j :=
        funext fun ω => by simp [Zc, hj]
      rw [e]; exact ih

lemma measurable_idx {α : Type*} [MeasurableSpace α] {t : α → ℝ} (ht : Measurable t)
    {g : α → (Eu d × ℝ) × (Fin N → Ξ)} (hg : Measurable g) :
    Measurable (fun p => idx h (t p) (g p)) := by
  unfold idx
  have : Measurable (fun p => ⌊t p / h + th (g p)⌋₊) :=
    ((ht.div_const h).add (measurable_th.comp hg)).nat_floor
  exact (measurable_from_top (f := fun n : ℕ => min N n)).comp this

lemma measurable_Zc_idx (hstep : Measurable (fun p : ℝ × Eu d × Ξ => step p.1 p.2.1 p.2.2))
    {α : Type*} [MeasurableSpace α] {t : α → ℝ} (ht : Measurable t)
    {g : α → (Eu d × ℝ) × (Fin N → Ξ)} (hg : Measurable g) :
    Measurable (fun p => Zc h step (idx h (t p) (g p)) (g p)) := by
  have h1 : Measurable (fun q : α × ℕ => Zc h step q.2 (g q.1)) :=
    measurable_from_prod_countable_left fun k => (measurable_Zc hstep k).comp hg
  exact h1.comp (measurable_id.prodMk (measurable_idx ht hg))

lemma measurable_Xc (hstep : Measurable (fun p : ℝ × Eu d × Ξ => step p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ≥0 × ((Eu d × ℝ) × (Fin N → Ξ)) => Xc h step p.1 p.2) :=
  measurable_Zc_idx hstep (measurable_coe_nnreal_real.comp measurable_fst) measurable_snd

lemma idx_le (t : ℝ) (ω : (Eu d × ℝ) × (Fin N → Ξ)) : idx h t ω ≤ N := min_le_left _ _

lemma idx_mono (hh : 0 < h) {s t : ℝ} (hst : s ≤ t) (ω : (Eu d × ℝ) × (Fin N → Ξ)) :
    idx h s ω ≤ idx h t ω := by
  unfold idx
  refine min_le_min le_rfl (Nat.floor_le_floor ?_)
  have := div_le_div_of_nonneg_right hst hh.le
  linarith

lemma idx_eq_floor (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) (hN : t / h + 1 < N)
    (ω : (Eu d × ℝ) × (Fin N → Ξ)) : idx h t ω = ⌊t / h + th ω⌋₊ := by
  unfold idx
  refine min_eq_right ?_
  have h1 : (⌊t / h + th ω⌋₊ : ℝ) ≤ t / h + th ω := Nat.floor_le (by
    have := th_nonneg ω; positivity)
  have h2 := th_lt_one ω
  have : (⌊t / h + th ω⌋₊ : ℝ) < N := by linarith
  exact_mod_cast this.le

lemma tau_idx (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) (hN : t / h + 1 < N)
    (ω : (Eu d × ℝ) × (Fin N → Ξ)) :
    tau h ω (idx h t ω) ≤ t ∧ t < tau h ω (idx h t ω) + h := by
  rw [idx_eq_floor hh ht hN, tau]
  have hx : 0 ≤ t / h + th ω := by have := th_nonneg ω; positivity
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one (t / h + th ω)
  have e : t = h * (t / h) := by field_simp
  constructor
  · calc h * ((⌊t / h + th ω⌋₊ : ℝ) - th ω) ≤ h * (t / h) :=
          mul_le_mul_of_nonneg_left (by linarith) hh.le
      _ = t := e.symm
  · calc t = h * (t / h) := e
      _ < h * ((⌊t / h + th ω⌋₊ : ℝ) - th ω) + h := by nlinarith

lemma idx_cell (hh : 0 < h) (k : ℕ) (hk : k < N) (ω : (Eu d × ℝ) × (Fin N → Ξ)) {u : ℝ}
    (hu : u ∈ Ioo (tau h ω k) (tau h ω k + h)) : idx h ((u.toNNReal : ℝ≥0) : ℝ) ω = k := by
  obtain ⟨hu1, hu2⟩ := hu
  unfold tau at hu1 hu2
  have h0 := th_nonneg ω
  have h1 := th_lt_one ω
  have key : (k : ℝ) ≤ ((u.toNNReal : ℝ≥0) : ℝ) / h + th ω ∧
      ((u.toNNReal : ℝ≥0) : ℝ) / h + th ω < k + 1 := by
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [Real.coe_toNNReal _ hu0]
      have e1 : h * ((k : ℝ) - th ω) / h = k - th ω := by field_simp
      have a1 : (k : ℝ) - th ω < u / h := by
        rw [← e1]; exact div_lt_div_of_pos_right hu1 hh
      have a2 : u / h < (k : ℝ) - th ω + 1 := by
        have : u / h < (h * ((k : ℝ) - th ω) + h) / h := div_lt_div_of_pos_right hu2 hh
        rw [add_div, e1, div_self hh.ne'] at this; exact this
      constructor <;> linarith
    · rw [Real.toNNReal_of_nonpos hu0.le]
      simp only [NNReal.coe_zero, zero_div, zero_add]
      have hk0 : (k : ℝ) < th ω + 0 := by
        have : h * ((k : ℝ) - th ω) < 0 := by linarith
        have := (mul_neg_iff.1 this)
        rcases this with ⟨-, h2⟩ | ⟨h2, -⟩
        · linarith
        · linarith
      have hk : k = 0 := by
        have : (k : ℝ) < 1 := by linarith
        exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
      subst hk
      simp only [Nat.cast_zero, zero_add]
      exact ⟨h0, h1⟩
  have hfl : ⌊((u.toNNReal : ℝ≥0) : ℝ) / h + th ω⌋₊ = k :=
    (Nat.floor_eq_iff (by have := key.1; positivity)).2 key
  unfold idx
  rw [hfl]
  exact min_eq_right hk.le

end LevyENC

end

-- ===== Solutions.ENC.ChainMP =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal BoundedContinuousFunction

namespace LevyENC

variable {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {N : ℕ}
variable {h : ℝ} {step : ℝ → Eu d → Ξ → Eu d}

lemma measurable_intervalIntegral_param {α : Type*} [MeasurableSpace α] {F : α → ℝ → ℝ}
    (hF : Measurable (fun p : α × ℝ => F p.1 p.2)) {a b : ℝ} (hab : a ≤ b) :
    Measurable (fun x => ∫ u in a..b, F x u) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable

lemma intervalIntegrable_of_bdd {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ u, |g u| ≤ C)
    (a b : ℝ) : IntervalIntegrable g volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hg.aestronglyMeasurable
    (ae_of_all _ fun u => by show ‖g u‖ ≤ C; rw [Real.norm_eq_abs]; exact hC u)

lemma abs_prod_bcf_le {m : ℕ} (H : Fin m → Eu d →ᵇ ℝ) (hH : ∀ i, ‖H i‖ ≤ 1) (x : Fin m → Eu d) :
    |∏ i, H i (x i)| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [← Real.norm_eq_abs]
  exact ((H i).norm_coe_le_norm _).trans (hH i)

lemma sum_fin_ite_le (e x : ℝ) (he : 0 ≤ e) (hx : 0 ≤ x) :
    ∑ j : Fin N, (if ((j : ℕ) : ℝ) < x then e else 0) ≤ (x + 1) * e := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if (j : ℝ) < x then e else 0) N, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ he
  have hsub : (Finset.range N).filter (fun j : ℕ => (j : ℝ) < x) ⊆ Finset.range ⌈x⌉₊ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact Nat.lt_ceil.2 hj.2
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range] at h1
  have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have : (((Finset.range N).filter (fun j : ℕ => (j : ℝ) < x)).card : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast h1
  linarith

section
variable {G : ℝ → Eu d → ℝ}

lemma measurable_G_Xc (hstep : Measurable (fun p : ℝ × Eu d × Ξ => step p.1 p.2.1 p.2.2))
    (hG : Measurable (fun p : ℝ × Eu d => G p.1 p.2)) :
    Measurable (fun p : ((Eu d × ℝ) × (Fin N → Ξ)) × ℝ =>
      G p.2 (Xc h step p.2.toNNReal p.1)) := by
  refine hG.comp (measurable_snd.prodMk ?_)
  exact measurable_Zc_idx hstep (measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp
    measurable_snd)) measurable_fst

lemma path_integral_split (hh : 0 < h) (hstep : Measurable (fun p : ℝ × Eu d × Ξ => step p.1 p.2.1 p.2.2))
    (hG : Measurable (fun p : ℝ × Eu d => G p.1 p.2)) {CG : ℝ} (hGb : ∀ u x, |G u x| ≤ CG)
    (ω : (Eu d × ℝ) × (Fin N → Ξ)) {s t T : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hN : T / h + 1 < N) :
    |(∫ u in s..t, G u (Xc h step u.toNNReal ω)) -
      ∑ k ∈ Finset.Ico (idx h s ω) (idx h t ω),
        ∫ u in tau h ω k..tau h ω k + h, G u (Zc h step k ω)| ≤ 2 * h * CG := by
  set g : ℝ → ℝ := fun u => G u (Xc h step u.toNNReal ω) with hg
  have hgm : Measurable g :=
    (measurable_G_Xc hstep hG).comp (measurable_const.prodMk measurable_id)
  have hint : ∀ a b, IntervalIntegrable g volume a b := intervalIntegrable_of_bdd hgm (fun u => hGb _ _)
  have hTh : T / h ≥ t / h := div_le_div_of_nonneg_right htT hh.le
  have hTs : T / h ≥ s / h := div_le_div_of_nonneg_right (hst.trans htT) hh.le
  have hNt : t / h + 1 < N := by linarith
  have hNs : s / h + 1 < N := by linarith
  set Ks := idx h s ω
  set Kt := idx h t ω
  have hKst : Ks ≤ Kt := idx_mono hh hst ω
  have hKtN : Kt < N := by
    have e : Kt = ⌊t / h + th ω⌋₊ := idx_eq_floor hh (hs.trans hst) hNt ω
    have h1 : (⌊t / h + th ω⌋₊ : ℝ) ≤ t / h + th ω := Nat.floor_le (by
      have := th_nonneg ω; have : 0 ≤ t / h := div_nonneg (hs.trans hst) hh.le; positivity)
    have h2 := th_lt_one ω
    have : (Kt : ℝ) < N := by rw [e]; linarith
    exact_mod_cast this
  have hcell : ∀ k ∈ Finset.Ico Ks Kt, ∫ u in tau h ω k..tau h ω (k + 1), g u =
      ∫ u in tau h ω k..tau h ω k + h, G u (Zc h step k ω) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have e : tau h ω (k + 1) = tau h ω k + h := by unfold tau; push_cast; ring
    rw [e, intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    simp only [hg, Xc, idx_cell hh k (by omega) ω hu]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k => tau h ω k)
    (f := g) (μ := volume) hKst (fun k _ => hint _ _)
  rw [Finset.sum_congr rfl hcell] at hsum
  set a := tau h ω Ks
  set c := tau h ω Kt
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hint a s) (hint s t)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hint a c) (hint c t)
  have hb1 : ‖∫ u in a..s, g u‖ ≤ CG * |s - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
      rw [Real.norm_eq_abs]; exact hGb _ _
  have hb2 : ‖∫ u in c..t, g u‖ ≤ CG * |t - c| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
      rw [Real.norm_eq_abs]; exact hGb _ _
  obtain ⟨ha1, ha2⟩ := tau_idx hh hs hNs ω
  obtain ⟨hc1, hc2⟩ := tau_idx hh (hs.trans hst) hNt ω
  have hCG : 0 ≤ CG := (abs_nonneg _).trans (hGb 0 0)
  have e1 : |s - a| ≤ h := by rw [abs_of_nonneg (by linarith)]; linarith
  have e2 : |t - c| ≤ h := by rw [abs_of_nonneg (by linarith)]; linarith
  rw [Real.norm_eq_abs] at hb1 hb2
  have : (∫ u in s..t, g u) - ∑ k ∈ Finset.Ico Ks Kt,
      ∫ u in tau h ω k..tau h ω k + h, G u (Zc h step k ω) =
      (∫ u in c..t, g u) - ∫ u in a..s, g u := by
    rw [hsum]; linarith
  rw [this]
  calc _ ≤ |∫ u in c..t, g u| + |∫ u in a..s, g u| := abs_sub _ _
    _ ≤ CG * h + CG * h := add_le_add (hb2.trans (mul_le_mul_of_nonneg_left e2 hCG))
        (hb1.trans (mul_le_mul_of_nonneg_left e1 hCG))
    _ = 2 * h * CG := by ring

end

section
variable {G : ℝ → Eu d → ℝ}

lemma tau_lt_of_lt_idx (hh : 0 < h) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hN : T / h + 1 < N)
    (ω : (Eu d × ℝ) × (Fin N → Ξ)) {j : ℕ} (hj : j < idx h t ω) : tau h ω j ≤ T ∧ (j : ℝ) < T / h + 1 := by
  have hNt : t / h + 1 < N := by linarith [div_le_div_of_nonneg_right htT hh.le]
  have e : idx h t ω = ⌊t / h + th ω⌋₊ := idx_eq_floor hh ht hNt ω
  have hc := (tau_idx hh ht hNt ω).1
  have hj' : (j : ℝ) + 1 ≤ idx h t ω := by exact_mod_cast hj
  have h1 : (⌊t / h + th ω⌋₊ : ℝ) ≤ t / h + th ω := Nat.floor_le (by
    have := th_nonneg ω; have : 0 ≤ t / h := div_nonneg ht hh.le; positivity)
  have h2 := th_lt_one ω
  have h3 := th_nonneg ω
  rw [e] at hj'
  constructor
  · have : tau h ω j ≤ tau h ω (idx h t ω) := by
      unfold tau
      refine mul_le_mul_of_nonneg_left ?_ hh.le
      rw [e]; linarith
    linarith
  · linarith [div_le_div_of_nonneg_right htT hh.le]

theorem chain_mp (β : Measure (Eu d × ℝ)) [IsProbabilityMeasure β] (η : Measure Ξ)
    [IsProbabilityMeasure η]
    (hh : 0 < h) (hstep : Measurable (fun p : ℝ × Eu d × Ξ => step p.1 p.2.1 p.2.2))
    {f : Eu d → ℝ} (hf : Continuous f) {Cf : ℝ} (hfb : ∀ x, |f x| ≤ Cf)
    (hG : Measurable (fun p : ℝ × Eu d => G p.1 p.2)) {CG : ℝ} (hGb : ∀ u x, |G u x| ≤ CG)
    {T : ℝ} (hN : T / h + 1 < N) {e : ℝ}
    (he : ∀ τ, τ ≤ T → ∀ x, |∫ ξ, f (step τ x ξ) ∂η - f x - ∫ u in τ..τ + h, G u x| ≤ e)
    (s t : ℝ≥0) (hst : s ≤ t) (htT : (t : ℝ) ≤ T) (m : ℕ) (r : Fin m → ℝ≥0) (hr : ∀ i, r i ≤ s)
    (H : Fin m → Eu d →ᵇ ℝ) (hH : ∀ i, ‖H i‖ ≤ 1) :
    |∫ ω, (f (Xc h step t ω) - f (Xc h step s ω) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (Xc h step u.toNNReal ω)) *
        ∏ i, H i (Xc h step (r i) ω) ∂(β.prod (Measure.pi fun _ : Fin N => η))| ≤
      (T / h + 2) * e + 2 * h * CG := by
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hst' : (s : ℝ) ≤ t := hst
  have hT0 : 0 ≤ T := hs0.trans (hst'.trans htT)
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he 0 hT0 0)
  have hCG : 0 ≤ CG := (abs_nonneg _).trans (hGb 0 0)
  have hCf : 0 ≤ Cf := (abs_nonneg _).trans (hfb 0)
  set P := β.prod (Measure.pi fun _ : Fin N => η) with hP
  -- auxiliary objects
  let Ind : ℕ → (Eu d × ℝ) × (Fin N → Ξ) → ℝ := fun j ω =>
    if idx h s ω ≤ j ∧ j < idx h t ω then 1 else 0
  let cc : ℕ → (Eu d × ℝ) × (Fin N → Ξ) → ℝ := fun j ω =>
    ∫ u in tau h ω j..tau h ω j + h, G u (Zc h step j ω)
  let Hk : ℕ → (Eu d × ℝ) × (Fin N → Ξ) → ℝ := fun j ω =>
    ∏ i, H i (Zc h step (min (idx h (r i) ω) j) ω)
  let Φ : Fin N → (Eu d × ℝ) × (Fin N → Ξ) → Ξ → ℝ := fun j p ξ =>
    Ind j p * (f (step (tau h p j) (Zc h step j p) ξ) - f (Zc h step j p) - cc j p) * Hk j p
  let HH : (Eu d × ℝ) × (Fin N → Ξ) → ℝ := fun ω => ∏ i, H i (Xc h step (r i) ω)
  let I : (Eu d × ℝ) × (Fin N → Ξ) → ℝ := fun ω => ∫ u in (s : ℝ)..(t : ℝ), G u (Xc h step u.toNNReal ω)
  let R : (Eu d × ℝ) × (Fin N → Ξ) → ℝ := fun ω => (∑ j : Fin N, Ind j ω * cc j ω) - I ω
  -- basic bounds
  have hInd01 : ∀ j ω, Ind j ω = 0 ∨ Ind j ω = 1 := fun j ω => by
    simp only [Ind]; split_ifs <;> simp
  have hIndb : ∀ j ω, |Ind j ω| ≤ 1 := fun j ω => by
    rcases hInd01 j ω with h0 | h0 <;> rw [h0] <;> norm_num
  have hccb : ∀ j ω, |cc j ω| ≤ h * CG := fun j ω => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := tau h ω j) (b := tau h ω j + h)
      (f := fun u => G u (Zc h step j ω)) (C := CG) fun u _ => by rw [Real.norm_eq_abs]; exact hGb _ _
    rw [Real.norm_eq_abs] at this
    simp only [cc]
    calc _ ≤ CG * |tau h ω j + h - tau h ω j| := this
      _ = h * CG := by rw [add_sub_cancel_left, abs_of_pos hh]; ring
  have hHkb : ∀ j ω, |Hk j ω| ≤ 1 := fun j ω =>
    abs_prod_bcf_le H hH (fun i => Zc h step (min (idx h (r i) ω) j) ω)
  have hHHb : ∀ ω, |HH ω| ≤ 1 := fun ω => abs_prod_bcf_le H hH (fun i => Xc h step (r i) ω)
  -- measurability
  have hZm := measurable_Zc (h := h) (N := N) hstep
  have hIndm : ∀ j, Measurable (Ind j) := fun j => by
    refine Measurable.ite ?_ measurable_const measurable_const
    have h1 : Measurable (fun ω : (Eu d × ℝ) × (Fin N → Ξ) => idx h s ω) :=
      measurable_idx measurable_const measurable_id
    have h2 : Measurable (fun ω : (Eu d × ℝ) × (Fin N → Ξ) => idx h t ω) :=
      measurable_idx measurable_const measurable_id
    exact (measurableSet_le h1 measurable_const).inter (measurableSet_lt measurable_const h2)
  have hccm : ∀ j, Measurable (cc j) := fun j => by
    have e : cc j = fun ω => ∫ v in (0 : ℝ)..h, G (tau h ω j + v) (Zc h step j ω) := by
      funext ω
      simp only [cc]
      rw [intervalIntegral.integral_comp_add_left (fun u => G u (Zc h step j ω)) (tau h ω j)]
      simp
    rw [e]
    exact measurable_intervalIntegral_param (hG.comp
      ((((measurable_tau j).comp measurable_fst).add measurable_snd).prodMk ((hZm j).comp measurable_fst)))
      hh.le
  have hHkm : ∀ j, Measurable (Hk j) := fun j => by
    refine Finset.measurable_prod _ fun i _ => ?_
    refine (H i).continuous.measurable.comp ?_
    have h1 : Measurable (fun q : ((Eu d × ℝ) × (Fin N → Ξ)) × ℕ => Zc h step q.2 q.1) :=
      measurable_from_prod_countable_left fun k => hZm k
    refine h1.comp (measurable_id.prodMk ?_)
    exact (measurable_from_top (f := fun n : ℕ => min n j)).comp
      (measurable_idx measurable_const measurable_id)
  have hHHm : Measurable HH := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact (H i).continuous.measurable.comp
      (measurable_Zc_idx hstep measurable_const measurable_id)
  have hIm : Measurable I := measurable_intervalIntegral_param
    (measurable_G_Xc hstep hG) hst'
  have hΦm : ∀ j : Fin N, Measurable (fun p : ((Eu d × ℝ) × (Fin N → Ξ)) × Ξ => Φ j p.1 p.2) := by
    intro j
    refine (((hIndm j).comp measurable_fst).mul ?_).mul ((hHkm j).comp measurable_fst)
    refine ((hf.measurable.comp ?_).sub (hf.measurable.comp ((hZm j).comp measurable_fst))).sub
      ((hccm j).comp measurable_fst)
    exact hstep.comp (((measurable_tau j).comp measurable_fst).prodMk
      (((hZm j).comp measurable_fst).prodMk measurable_snd))
  have hΦb : ∀ j p ξ, |Φ j p ξ| ≤ 2 * Cf + h * CG := fun j p ξ => by
    simp only [Φ, abs_mul]
    have a1 := hIndb j p
    have a2 := hHkb j p
    have a3 : |f (step (tau h p j) (Zc h step j p) ξ) - f (Zc h step j p) - cc j p| ≤ 2 * Cf + h * CG := by
      have := hfb (step (tau h p j) (Zc h step j p) ξ)
      have := hfb (Zc h step j p)
      have := hccb j p
      calc _ ≤ |f (step (tau h p j) (Zc h step j p) ξ)| + |f (Zc h step j p)| + |cc j p| := by
            refine (abs_sub _ _).trans ?_; gcongr; exact abs_sub _ _
        _ ≤ _ := by linarith
    have hpos : 0 ≤ 2 * Cf + h * CG := by positivity
    calc |Ind j p| * |f (step (tau h p j) (Zc h step j p) ξ) - f (Zc h step j p) - cc j p| * |Hk j p|
        ≤ 1 * (2 * Cf + h * CG) * 1 := by gcongr
      _ = _ := by ring
  -- the pathwise identity
  have hpath : ∀ ω, (f (Xc h step t ω) - f (Xc h step s ω) - I ω) * HH ω =
      ∑ j : Fin N, Φ j ω (ω.2 j) + R ω * HH ω := by
    intro ω
    have hTh : T / h ≥ (t : ℝ) / h := div_le_div_of_nonneg_right htT hh.le
    have hKst : idx h s ω ≤ idx h t ω := idx_mono hh hst' ω
    have hKtN : idx h t ω ≤ N := idx_le _ ω
    -- telescoping
    have tele : f (Xc h step t ω) - f (Xc h step s ω) =
        ∑ j : Fin N, Ind j ω * (f (Zc h step (j + 1) ω) - f (Zc h step j ω)) := by
      have e1 := Finset.sum_Ico_sub (fun j => f (Zc h step j ω)) hKst
      simp only [Xc]
      rw [← e1]
      rw [Fin.sum_univ_eq_sum_range (fun j => Ind j ω * (f (Zc h step (j + 1) ω) - f (Zc h step j ω))) N]
      simp only [Ind, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      omega
    have hIH : ∀ j : Fin N, Ind j ω * HH ω = Ind j ω * Hk j ω := fun j => by
      rcases hInd01 j ω with h0 | h0
      · rw [h0, zero_mul, zero_mul]
      · rw [h0]
        have hj : idx h s ω ≤ j := by
          simp only [Ind] at h0; split_ifs at h0 with hc
          · exact hc.1
          · norm_num at h0
        simp only [HH, Hk, one_mul, Xc]
        refine Finset.prod_congr rfl fun i _ => ?_
        have : idx h (r i) ω ≤ j := (idx_mono hh (by exact_mod_cast hr i) ω).trans hj
        rw [min_eq_left this]
    have hΦ : ∀ j : Fin N, Φ j ω (ω.2 j) =
        Ind j ω * (f (Zc h step (j + 1) ω) - f (Zc h step j ω)) * HH ω - Ind j ω * cc j ω * HH ω := by
      intro j
      simp only [Φ]
      have hz := Zc_succ (h := h) (step := step) (j : ℕ) j.2 ω
      simp only [Fin.eta] at hz
      rw [← hz]
      have := hIH j
      calc Ind j ω * (f (Zc h step (j + 1) ω) - f (Zc h step j ω) - cc j ω) * Hk j ω
          = (f (Zc h step (j + 1) ω) - f (Zc h step j ω) - cc j ω) * (Ind j ω * Hk j ω) := by ring
        _ = (f (Zc h step (j + 1) ω) - f (Zc h step j ω) - cc j ω) * (Ind j ω * HH ω) := by rw [this]
        _ = _ := by ring
    rw [Finset.sum_congr rfl fun j _ => hΦ j, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, ← tele]
    simp only [R]
    ring
  -- integrability
  have hint : ∀ j : Fin N, Integrable (fun ω => Φ j ω (ω.2 j)) P := fun j =>
    Integrable.of_bound ((hΦm j).comp (measurable_id.prodMk
      ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable (2 * Cf + h * CG)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hΦb _ _ _)
  have hRm : Measurable R := by
    have : Measurable (fun ω => ∑ j : Fin N, Ind j ω * cc j ω) :=
      Finset.measurable_sum _ fun j _ => (hIndm j).mul (hccm j)
    exact this.sub hIm
  have hRb : ∀ ω, |R ω| ≤ 2 * h * CG := by
    intro ω
    have hsplit := path_integral_split (G := G) hh hstep hG hGb ω hs0 hst' htT hN
    have e : ∑ j : Fin N, Ind j ω * cc j ω =
        ∑ k ∈ Finset.Ico (idx h s ω) (idx h t ω), ∫ u in tau h ω k..tau h ω k + h, G u (Zc h step k ω) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => Ind j ω * cc j ω) N]
      simp only [Ind, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      congr 1
      ext j
      have := idx_le (h := h) (t : ℝ) ω
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      omega
    simp only [R]
    rw [e, abs_sub_comm]
    exact hsplit
  have hintR : Integrable (fun ω => R ω * HH ω) P :=
    Integrable.of_bound (hRm.mul hHHm).aestronglyMeasurable (2 * h * CG)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |R ω| * |HH ω| ≤ 2 * h * CG * 1 := mul_le_mul (hRb ω) (hHHb ω) (abs_nonneg _) (by positivity)
          _ = _ := mul_one _)
  -- integrate
  have hI : ∫ ω, (f (Xc h step t ω) - f (Xc h step s ω) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (Xc h step u.toNNReal ω)) * ∏ i, H i (Xc h step (r i) ω) ∂P =
      ∑ j : Fin N, ∫ ω, Φ j ω (ω.2 j) ∂P + ∫ ω, R ω * HH ω ∂P := by
    rw [← integral_finset_sum _ fun j _ => hint j, ← integral_add (integrable_finset_sum _ fun j _ => hint j) hintR]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact hpath ω
  rw [hI]
  -- per-step bounds
  have hstepb : ∀ j : Fin N, |∫ ω, Φ j ω (ω.2 j) ∂P| ≤ if ((j : ℕ) : ℝ) < T / h + 1 then e else 0 := by
    intro j
    by_cases hj : ((j : ℕ) : ℝ) < T / h + 1
    · rw [if_pos hj]
      refine integral_update_bound β η j (Φ j) (hΦm j) _ (hΦb j) ?_ e ?_
      · intro b ω ξ' ξ
        have hZ : ∀ i, i ≤ (j : ℕ) → Zc h step i (b, Function.update ω j ξ') = Zc h step i (b, ω) :=
          fun i hi => Zc_update j ξ' b ω i hi
        have hidx : ∀ v, idx h v (b, Function.update ω j ξ') = idx h v (b, ω) := fun v => rfl
        have htau : ∀ i, tau h (b, Function.update ω j ξ') i = tau h (b, ω) i := fun i => rfl
        have hHk' : Hk j (b, Function.update ω j ξ') = Hk j (b, ω) :=
          Finset.prod_congr rfl fun i _ => by simp only [hidx]; rw [hZ _ (min_le_right _ _)]
        have hcc' : cc j (b, Function.update ω j ξ') = cc j (b, ω) := by
          simp only [cc, htau, hZ j le_rfl]
        have hInd' : Ind j (b, Function.update ω j ξ') = Ind j (b, ω) := rfl
        simp only [Φ]
        rw [hHk', hcc', hInd', hZ j le_rfl, htau]
      · intro p
        have hfi : Integrable (fun ξ => f (step (tau h p j) (Zc h step j p) ξ)) η :=
          Integrable.of_bound (hf.measurable.comp (hstep.comp (measurable_const.prodMk
            (measurable_const.prodMk measurable_id)))).aestronglyMeasurable Cf
            (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact hfb _)
        have e1 : ∫ ξ, Φ j p ξ ∂η = Ind j p * Hk j p *
            (∫ ξ, f (step (tau h p j) (Zc h step j p) ξ) ∂η - f (Zc h step j p) - cc j p) := by
          have e2 : ∫ ξ, (f (step (tau h p j) (Zc h step j p) ξ) - f (Zc h step j p) - cc j p) ∂η =
              ∫ ξ, f (step (tau h p j) (Zc h step j p) ξ) ∂η - f (Zc h step j p) - cc j p := by
            rw [integral_sub (by exact hfi.sub (integrable_const _)) (integrable_const _),
              integral_sub hfi (integrable_const _)]
            simp
          simp only [Φ]
          rw [integral_mul_const, integral_const_mul, e2]
          ring
        rw [e1]
        rcases hInd01 j p with h0 | h0
        · rw [h0]; simp [he0]
        · have hjt : (j : ℕ) < idx h t p := by
            simp only [Ind] at h0; split_ifs at h0 with hc
            · exact hc.2
            · norm_num at h0
          have hτ := (tau_lt_of_lt_idx hh (hs0.trans hst') htT hN p hjt).1
          have hb := he (tau h p j) hτ (Zc h step j p)
          have hcc : cc j p = ∫ u in tau h p j..tau h p j + h, G u (Zc h step j p) := rfl
          rw [h0, one_mul, abs_mul, hcc]
          calc |Hk j p| * |∫ ξ, f (step (tau h p j) (Zc h step j p) ξ) ∂η - f (Zc h step j p) -
                ∫ u in tau h p j..tau h p j + h, G u (Zc h step j p)| ≤ 1 * e :=
                mul_le_mul (hHkb j p) hb (abs_nonneg _) zero_le_one
            _ = e := one_mul e
    · rw [if_neg hj]
      have hz : ∀ ω, Φ j ω (ω.2 j) = 0 := by
        intro ω
        have h0 : Ind j ω = 0 := by
          simp only [Ind]
          rw [if_neg]
          rintro ⟨-, hjt⟩
          exact hj (tau_lt_of_lt_idx hh (hs0.trans hst') htT hN ω hjt).2
        simp only [Φ, h0, zero_mul]
      simp [hz]
  have hsum : |∑ j : Fin N, ∫ ω, Φ j ω (ω.2 j) ∂P| ≤ (T / h + 2) * e := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hstepb j).trans ?_
    have := sum_fin_ite_le (N := N) e (T / h + 1) he0 (by positivity)
    calc _ ≤ (T / h + 1 + 1) * e := this
      _ = (T / h + 2) * e := by ring
  have hRint : |∫ ω, R ω * HH ω ∂P| ≤ 2 * h * CG :=
    abs_integral_le_of_abs_le P fun ω => by
      rw [abs_mul]
      calc |R ω| * |HH ω| ≤ 2 * h * CG * 1 := mul_le_mul (hRb ω) (hHHb ω) (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
  exact (abs_add_le _ _).trans (add_le_add hsum hRint)

end

end LevyENC

end

-- ===== Solutions.ENC.ChainProps =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace LevyENC

/-- uniform law of the offset -/
noncomputable def vt : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure vt := ⟨by simp [vt]⟩

variable {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {N : ℕ}
variable {h : ℝ} {step : ℝ → Eu d → Ξ → Eu d}

lemma Xc_zero (ω : (Eu d × ℝ) × (Fin N → Ξ)) : Xc h step 0 ω = ω.1.1 := by
  have : idx h ((0 : ℝ≥0) : ℝ) ω = 0 := by
    unfold idx
    have h1 : ⌊((0 : ℝ≥0) : ℝ) / h + th ω⌋₊ = 0 := by
      simp only [NNReal.coe_zero, zero_div, zero_add]
      exact Nat.floor_eq_zero.2 (th_lt_one ω)
    rw [h1]; simp
  simp only [Xc, this]; rfl

lemma init_law (μ : Measure (Eu d)) [IsProbabilityMeasure μ] (η : Measure Ξ) [IsProbabilityMeasure η] :
    Measure.map (Xc h step 0) ((μ.prod vt).prod (Measure.pi fun _ : Fin N => η)) = μ := by
  have e : (Xc h step 0 : (Eu d × ℝ) × (Fin N → Ξ) → Eu d) = Prod.fst ∘ Prod.fst :=
    funext fun ω => Xc_zero ω
  rw [e, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
    Measure.map_fst_prod, measure_univ, one_smul]

lemma tight1 (hstep : Measurable (fun p : ℝ × Eu d × Ξ => step p.1 p.2.1 p.2.2))
    (P : Measure ((Eu d × ℝ) × (Fin N → Ξ))) [IsProbabilityMeasure P] (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ t : ℝ≥0, P {w | R < ‖Xc h step t w‖} ≤ ENNReal.ofReal ε := by
  set S : (Eu d × ℝ) × (Fin N → Ξ) → ℝ := fun ω => ∑ j ∈ Finset.range (N + 1), ‖Zc h step j ω‖
  have hSm : Measurable S := Finset.measurable_sum _ fun j _ => (measurable_Zc hstep j).norm
  have hle : ∀ t ω, ‖Xc h step t ω‖ ≤ S ω := fun t ω =>
    Finset.single_le_sum (f := fun j => ‖Zc h step j ω‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (idx_le _ ω)))
  set A : ℕ → Set ((Eu d × ℝ) × (Fin N → Ξ)) := fun n => {ω | (n : ℝ) < S ω}
  have hA : Tendsto (P ∘ A) atTop (𝓝 (P (⋂ n, A n))) :=
    tendsto_measure_iInter_atTop (fun n => (measurableSet_lt measurable_const hSm).nullMeasurableSet)
      (fun m n hmn ω hω => show (m : ℝ) < S ω from lt_of_le_of_lt (by exact_mod_cast hmn) hω) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ n, A n) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, not_lt, A, mem_setOf_eq]
    obtain ⟨n, hn⟩ := exists_nat_ge (S ω)
    exact ⟨n, hn⟩
  rw [hempty, measure_empty] at hA
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  obtain ⟨n, hn⟩ := (hA.eventually (gt_mem_nhds hpos)).exists
  refine ⟨n, fun t => (measure_mono fun ω hω => ?_).trans hn.le⟩
  exact lt_of_lt_of_le hω (hle t ω)

lemma bad_measure (hh : 0 < h) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    vt {θ : ℝ | ⌊a / h + Int.fract θ⌋₊ ≠ ⌊b / h + Int.fract θ⌋₊} ≤ ENNReal.ofReal (2 * ((b - a) / h)) := by
  set c := a / h
  set Δ := (b - a) / h
  have hc : 0 ≤ c := div_nonneg ha hh.le
  have hΔ : 0 ≤ Δ := div_nonneg (by linarith) hh.le
  have hbc : b / h = c + Δ := by simp only [c, Δ]; field_simp; ring
  set m : ℝ := (⌊c⌋₊ : ℝ) + 1
  have hsub : {θ : ℝ | ⌊a / h + Int.fract θ⌋₊ ≠ ⌊b / h + Int.fract θ⌋₊} ∩ Ico 0 1 ⊆
      Ico (m - c - Δ) (m - c) ∪ Ico (m + 1 - c - Δ) (m + 1 - c) := by
    rintro θ ⟨hne, h0, h1⟩
    simp only [mem_setOf_eq] at hne
    rw [Int.fract_eq_self.2 ⟨h0, h1⟩, hbc] at hne
    set K1 := ⌊c + θ⌋₊
    have hx : 0 ≤ c + θ := by linarith
    have hK1a := Nat.floor_le hx
    have hK1b := Nat.lt_floor_add_one (c + θ)
    have hmono : K1 ≤ ⌊c + Δ + θ⌋₊ := Nat.floor_le_floor (by linarith)
    have hK2 : K1 + 1 ≤ ⌊c + Δ + θ⌋₊ := by
      rcases Nat.lt_or_ge K1 ⌊c + Δ + θ⌋₊ with h | h
      · exact h
      · exact absurd (le_antisymm hmono h).symm (Ne.symm hne)
    have hK2r : ((K1 : ℝ) + 1) ≤ c + Δ + θ := by
      have := Nat.floor_le (by linarith : 0 ≤ c + Δ + θ)
      have : ((K1 + 1 : ℕ) : ℝ) ≤ ⌊c + Δ + θ⌋₊ := by exact_mod_cast hK2
      push_cast at this; linarith
    have hfc := Nat.floor_le hc
    have hfc2 := Nat.lt_floor_add_one c
    have hK1lo : ⌊c⌋₊ ≤ K1 := Nat.floor_le_floor (by linarith)
    have hK1hi : K1 ≤ ⌊c⌋₊ + 1 := by
      have : (K1 : ℝ) < ⌊c⌋₊ + 2 := by linarith
      have : K1 < ⌊c⌋₊ + 2 := by exact_mod_cast this
      omega
    rcases Nat.eq_or_lt_of_le hK1lo with heq | hlt
    · left
      have : (K1 : ℝ) = ⌊c⌋₊ := by rw [heq]
      constructor <;> simp only [m] <;> linarith
    · right
      have : K1 = ⌊c⌋₊ + 1 := by omega
      have : (K1 : ℝ) = ⌊c⌋₊ + 1 := by rw [this]; push_cast; ring
      constructor <;> simp only [m] <;> linarith
  rw [vt, Measure.restrict_apply' measurableSet_Ico]
  calc volume ({θ : ℝ | ⌊a / h + Int.fract θ⌋₊ ≠ ⌊b / h + Int.fract θ⌋₊} ∩ Ico 0 1)
      ≤ volume (Ico (m - c - Δ) (m - c) ∪ Ico (m + 1 - c - Δ) (m + 1 - c)) := measure_mono hsub
    _ ≤ volume (Ico (m - c - Δ) (m - c)) + volume (Ico (m + 1 - c - Δ) (m + 1 - c)) := measure_union_le _ _
    _ = ENNReal.ofReal Δ + ENNReal.ofReal Δ := by
        rw [Real.volume_Ico, Real.volume_Ico]; congr 1 <;> congr 1 <;> ring
    _ = ENNReal.ofReal (2 * Δ) := by rw [← ENNReal.ofReal_add hΔ hΔ]; ring_nf

lemma cont1 (hh : 0 < h) (μ : Measure (Eu d)) [IsProbabilityMeasure μ] (η : Measure Ξ)
    [IsProbabilityMeasure η] (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ≥0, dist s t ≤ δ →
      ((μ.prod vt).prod (Measure.pi fun _ : Fin N => η)) {w | ε < ‖Xc h step t w - Xc h step s w‖} ≤
        ENNReal.ofReal ε := by
  refine ⟨ε * h / 4, by positivity, fun s t hst => ?_⟩
  set P := (μ.prod vt).prod (Measure.pi fun _ : Fin N => η)
  set Bad : Set ℝ := {θ : ℝ | ⌊(s : ℝ) / h + Int.fract θ⌋₊ ≠ ⌊(t : ℝ) / h + Int.fract θ⌋₊}
  have hsub : {w | ε < ‖Xc h step t w - Xc h step s w‖} ⊆ (fun ω : (Eu d × ℝ) × (Fin N → Ξ) => ω.1.2) ⁻¹' Bad := by
    intro ω hω
    simp only [mem_setOf_eq] at hω
    simp only [mem_preimage, Bad, mem_setOf_eq]
    intro heq
    have : Xc h step t ω = Xc h step s ω := by
      simp only [Xc, idx, th]; rw [heq]
    rw [this, sub_self, norm_zero] at hω
    linarith
  have hpre : (fun ω : (Eu d × ℝ) × (Fin N → Ξ) => ω.1.2) ⁻¹' Bad = (univ ×ˢ Bad) ×ˢ univ := by
    ext ω; simp
  have hP : P ((fun ω : (Eu d × ℝ) × (Fin N → Ξ) => ω.1.2) ⁻¹' Bad) = vt Bad := by
    rw [hpre, Measure.prod_prod, Measure.prod_prod]; simp
  refine (measure_mono hsub).trans ?_
  rw [hP]
  have hd : |(t : ℝ) - s| ≤ ε * h / 4 := by rw [← NNReal.dist_eq, dist_comm]; exact hst
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b - a ≤ ε * h / 4 →
      vt {θ : ℝ | ⌊a / h + Int.fract θ⌋₊ ≠ ⌊b / h + Int.fract θ⌋₊} ≤ ENNReal.ofReal ε := by
    intro a b ha hab hba
    refine (bad_measure hh ha hab).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_div_assoc', div_le_iff₀ hh]; linarith
  rcases le_total (s : ℝ) t with h1 | h1
  · exact key s t s.2 h1 (by rw [abs_of_nonneg (by linarith)] at hd; exact hd)
  · have e : Bad = {θ : ℝ | ⌊(t : ℝ) / h + Int.fract θ⌋₊ ≠ ⌊(s : ℝ) / h + Int.fract θ⌋₊} := by
      ext θ; simp only [Bad, mem_setOf_eq]; exact ne_comm
    rw [e]
    exact key t s t.2 h1 (by rw [abs_of_nonpos (by linarith)] at hd; linarith)

end LevyENC

end

-- ===== Solutions.ENC.Main =====
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff BoundedContinuousFunction

namespace LevyENC
open LevyEN

theorem chain_zero
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin 0) →
      EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin 0) → Measure (EuclideanSpace ℝ (Fin 0)))
    (μ : Measure (EuclideanSpace ℝ (Fin 0))) [IsProbabilityMeasure μ] :
    ∃ (Ωs : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ωs n)),
      letI := mΩ
      ∃ (P : ∀ n, Measure (Ωs n)) (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin 0)),
        (∀ n, IsProbabilityMeasure (P n)) ∧
        (∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2)) ∧
        (∀ n, Measure.map (X n 0) (P n) = μ) ∧
        (∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ t : ℝ≥0, t ≤ T →
          P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε) ∧
        (∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
          dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε) ∧
        (∀ f : EuclideanSpace ℝ (Fin 0) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ n0 : ℕ, ∀ n, n0 ≤ n →
            ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ i, r i ≤ s) →
              ∀ h : Fin k → EuclideanSpace ℝ (Fin 0) →ᵇ ℝ, (∀ i, ‖h i‖ ≤ 1) →
                |∫ w, (f (X n t w) - f (X n s w) -
                    ∫ u in (s : ℝ)..(t : ℝ),
                      EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X n u.toNNReal w)) *
                    ∏ i, h i (X n (r i) w) ∂P n| ≤ ε) := by
  have hμ : μ = Measure.dirac 0 := by
    ext s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have : s = univ := eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
      subst this
      simp
  refine ⟨fun _ => Unit, fun _ => inferInstance, fun _ => Measure.dirac (), fun _ _ _ => 0,
    fun _ => inferInstance, fun _ => measurable_const, fun n => ?_, fun n T ε hε => ⟨0, fun t _ => by simp⟩,
    fun n T ε hε => ⟨1, one_pos, fun s t _ _ _ => ?_⟩, fun f hf hfc T ε hε => ⟨0, fun n _ s t _ _ k r _ h _ => ?_⟩⟩
  · rw [hμ, Measure.map_const]; simp
  · have : {w : Unit | ε < ‖(0 : EuclideanSpace ℝ (Fin 0)) - 0‖} = ∅ := by
      ext w; simp; linarith
    rw [this]; simp
  · have hL : ∀ u x, EthierKurtz.levyTypeOperator a b ν f u x = 0 := by
      intro u x
      unfold EthierKurtz.levyTypeOperator EthierKurtz.diffusionOperator
      have hb0 : ∀ z, b z = 0 := fun z => Subsingleton.elim _ _
      have : ∀ y : EuclideanSpace ℝ (Fin 0), f (x + y) - f x - fderiv ℝ f x y / (1 + ‖y‖ ^ 2) = 0 :=
        fun y => by rw [Subsingleton.elim y 0]; simp
      simp [this, hb0]
    simp [hL]
    exact hε.le

set_option maxHeartbeats 2000000 in
theorem chain_pos (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Measurable a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpsd : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ωs : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ωs n)),
      letI := mΩ
      ∃ (P : ∀ n, Measure (Ωs n)) (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d)),
        (∀ n, IsProbabilityMeasure (P n)) ∧
        (∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2)) ∧
        (∀ n, Measure.map (X n 0) (P n) = μ) ∧
        (∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ t : ℝ≥0, t ≤ T →
          P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε) ∧
        (∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
          dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε) ∧
        (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ n0 : ℕ, ∀ n, n0 ≤ n →
            ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ i, r i ≤ s) →
              ∀ h : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ, (∀ i, ‖h i‖ ≤ 1) →
                |∫ w, (f (X n t w) - f (X n s w) -
                    ∫ u in (s : ℝ)..(t : ℝ),
                      EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X n u.toNNReal w)) *
                    ∏ i, h i (X n (r i) w) ∂P n| ≤ ε) := by
  obtain ⟨M, hM⟩ := hbounded
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0)).1
  obtain ⟨Mν, hMν⟩ := (hsetwise univ MeasurableSet.univ).2
  have hMν0 : 0 ≤ Mν := (abs_nonneg _).trans (hMν (0, 0))
  set c : ℝ := 1 / (1 + 2 * Mν) with hc_def
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc_def, div_le_one (by positivity)]; linarith
  have h2c : 2 * Mν * c ≤ 1 := by
    rw [hc_def, ← mul_div_assoc, mul_one, div_le_one (by positivity)]; linarith
  set qn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hqn_def
  have hqn : ∀ n, 0 < qn n := fun n => by positivity
  have hqn1 : ∀ n, qn n ≤ 1 := fun n => by
    simp only [hqn_def]; rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  set hn : ℕ → ℝ := fun n => c * qn n ^ 8 with hhn_def
  have hhn : ∀ n, 0 < hn n := fun n => mul_pos hc (pow_pos (hqn n) 8)
  have hhn1 : ∀ n, hn n ≤ 1 := fun n => by
    have : qn n ^ 8 ≤ 1 := pow_le_one₀ (hqn n).le (hqn1 n)
    simp only [hhn_def]; nlinarith [hqn n]
  have hlam : ∀ n z, hn n * lam ν (qn n) z ≤ 1 := fun n z => by
    have hl := lam_le hfinite hsetwise hMν (hqn n) z
    have hq := hqn n
    have hq1 := hqn1 n
    have hl0 := lam_nonneg hfinite hsetwise (qn n) z
    calc hn n * lam ν (qn n) z ≤ c * qn n ^ 8 * (Mν * (1 + qn n ^ 2) / qn n ^ 2) :=
          mul_le_mul_of_nonneg_left hl (hhn n).le
      _ = c * Mν * (qn n ^ 6 * (1 + qn n ^ 2)) := by field_simp
      _ ≤ c * Mν * (1 * (1 + 1)) := by
          gcongr
          · exact pow_le_one₀ hq.le hq1
          · exact pow_le_one₀ hq.le hq1
      _ ≤ 1 := by nlinarith
  choose σ hσm hσsq hσsym using fun n => exists_sqrt_shift a ha hsym hpsd (qn n) (hqn n)
  choose Ψ hΨm hΨ using fun n => exists_jump_sampler hfinite hsetwise (hqn n) (hhn n).le (hlam n)
  set Nn : ℕ → ℕ := fun n => ⌈((n : ℝ) + 1) / hn n⌉₊ + 1 with hNn_def
  have hstep : ∀ n, Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × Nz d =>
      stepF b ν (σ n) (Ψ n) (qn n) (hn n) p.1 p.2.1 p.2.2) := fun n =>
    measurable_stepF hb (hσm n) (hΨm n) (measurable_mr hfinite hsetwise (qn n) (hqn n)) (hn n)
  refine ⟨fun n => (Eu d × ℝ) × (Fin (Nn n) → Nz d), fun n => inferInstance,
    fun n => (μ.prod vt).prod (Measure.pi fun _ => etaN d),
    fun n => Xc (hn n) (stepF b ν (σ n) (Ψ n) (qn n) (hn n)), fun n => inferInstance,
    fun n => measurable_Xc (hstep n), fun n => init_law μ (etaN d), ?_, ?_, ?_⟩
  · intro n T ε hε
    obtain ⟨R, hR⟩ := tight1 (hstep n) ((μ.prod vt).prod (Measure.pi fun _ : Fin (Nn n) => etaN d)) ε hε
    exact ⟨R, fun t _ => hR t⟩
  · intro n T ε hε
    obtain ⟨δ, hδ, hδ'⟩ := cont1 (N := Nn n) (step := stepF b ν (σ n) (Ψ n) (qn n) (hn n)) (hhn n) μ
      (etaN d) ε hε
    exact ⟨δ, hδ, fun s t _ _ hst => hδ' s t hst⟩
  intro f hf hfc T ε hε
  obtain ⟨A0, A1, A2, hC⟩ := C2Bnd_of_cs hf hfc
  obtain ⟨CG, hCG0, hCG⟩ := Lop_bound (a := a) (b := b) (ν := ν) ⟨M, hM⟩ hfinite hsetwise hf hfc
  obtain ⟨Cf, hCf⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hfb : ∀ x, |f x| ≤ Cf := fun x => by rw [← Real.norm_eq_abs]; exact hCf x
  have hA0 : 0 ≤ A0 := (abs_nonneg _).trans (hC.b0 0)
  have hA1 := hC.A1_nonneg
  have hA2 := hC.a2
  set D : ℝ := (d : ℝ) with hD
  set Bσ := Real.sqrt (M + 1) with hBσ
  set Cj := 4 * A0 + 3 * A1 + 2 * (D ^ 2 * A2) with hCj_def
  have hCj : 0 ≤ Cj := by positivity
  set W := 5 / 2 * D * Bσ ^ 2 + Cj with hW
  have hW0 : 0 ≤ W := by positivity
  set κ := ε / (4 * ((T : ℝ) + 2) * (W + 1)) with hκ_def
  have hκ : 0 < κ := by positivity
  obtain ⟨r, hr, hmod⟩ := p2_modulus hf hfc κ hκ
  have hK : IsCompact (cthickening 1 (tsupport f)) := hfc.isCompact.cthickening
  have hS : IsCompact (Iic (T + 1) ×ˢ cthickening 1 (tsupport f)) := IsCompact.prod (by rw [← Set.Icc_bot]; exact isCompact_Icc) hK
  obtain ⟨n1, hn1⟩ := dini_small hfinite hsetwise hS κ hκ
  obtain ⟨q0, hq0, hq0E⟩ := small_near_zero (polyE T c D M Mν A1 A2 Bσ CG) (polyE_cont ..)
    (polyE_zero ..) (ε / 2) (by positivity)
  obtain ⟨q1, hq1, hq1E⟩ := small_near_zero (smallE c D M Mν Bσ) (smallE_cont ..) (smallE_zero ..) r hr
  obtain ⟨n2, hn2⟩ := eventually_q q0 hq0
  obtain ⟨n3, hn3⟩ := eventually_q q1 hq1
  refine ⟨max (max n1 n2) (max n3 ⌈(T : ℝ)⌉₊), fun n hnn s t hst htT k rr hrr H hH => ?_⟩
  have hn1' : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnn
  have hn2' : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnn
  have hn3' : n3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnn
  have hnT : ⌈(T : ℝ)⌉₊ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnn
  have hJ : ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), (z.1 : ℝ) ≤ T + 1 →
      |∫ y in closedBall 0 (qn n), jint f z.2 y ∂(ν z)| ≤ Cj * κ := by
    intro z hz
    by_cases hx : z.2 ∈ cthickening 1 (tsupport f)
    · have hzS : z ∈ Iic (T + 1) ×ˢ cthickening 1 (tsupport f) :=
        ⟨by show z.1 ≤ T + 1; exact_mod_cast hz, hx⟩
      exact (small_jump_bound hfinite hsetwise hC (qn n) z z.2).trans
        (mul_le_mul_of_nonneg_left (hn1 n hn1' z hzS) hCj)
    · rw [small_jump_zero (hqn1 n) z hx, abs_zero]; positivity
  have hsm : hn n * (M + Mν * (1 + qn n ^ 2) / qn n ^ 2) + Real.sqrt (hn n * d) * Real.sqrt (M + 1) < r := by
    have := smallE_eq c D M Mν Bσ (qn n) hc.le (hqn n)
    simp only [hhn_def]
    rw [this]
    exact hq1E _ (hqn n) (hn3 n hn3')
  have he := fun τ (hτ : τ ≤ (T : ℝ)) x => one_step_F hb ha hfinite hsetwise hM hMν hf hfc hC (hqn n) (hqn1 n)
    (hhn n) (hhn1 n) (hσm n) (hσsq n) (hσsym n) (hΨm n) (hΨ n) hκ.le hmod hsm T.2 hJ τ hτ x
  have hN : (T : ℝ) / hn n + 1 < (Nn n : ℝ) := by
    have hT1 : (T : ℝ) < n + 1 := by
      have := Nat.le_ceil (T : ℝ)
      have h2 : ((⌈(T : ℝ)⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hnT
      linarith
    have h3 : (T : ℝ) / hn n < ((n : ℝ) + 1) / hn n := div_lt_div_of_pos_right hT1 (hhn n)
    have h4 := Nat.le_ceil (((n : ℝ) + 1) / hn n)
    simp only [hNn_def]; push_cast; linarith
  have hLm := measurable_Lop ha hb ⟨M, hM⟩ hfinite hsetwise hf
  have hGm : Measurable (fun p : ℝ × Eu d => Lop a b ν f (p.1.toNNReal, p.2)) :=
    hLm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hmain := chain_mp (G := fun u x => Lop a b ν f (u.toNNReal, x)) (μ.prod vt) (etaN d) (hhn n)
    (hstep n) hf.continuous hfb hGm (fun u x => hCG _) hN he s t hst (by exact_mod_cast htT) k rr hrr H hH
  refine hmain.trans ?_
  have hq := hqn n
  have htot := total_eq T c D M Mν A1 A2 Bσ CG Cj κ (qn n) hc hq
  have hp := hq0E (qn n) hq (hn2 n hn2')
  have hκW : ((T : ℝ) + 2 * (c * qn n ^ 8)) * W * κ ≤ ε / 4 := by
    have e1 : ((T : ℝ) + 2) * (W + 1) * κ = ε / 4 := by
      rw [hκ_def]; field_simp
    rw [← e1]
    have := hhn1 n
    simp only [hhn_def] at this
    gcongr
    · linarith
    · linarith
  simp only [hhn_def]
  rw [htot, ← hW]
  linarith

theorem chain_all (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Measurable a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpsd : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ωs : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ωs n)),
      letI := mΩ
      ∃ (P : ∀ n, Measure (Ωs n)) (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d)),
        (∀ n, IsProbabilityMeasure (P n)) ∧
        (∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2)) ∧
        (∀ n, Measure.map (X n 0) (P n) = μ) ∧
        (∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ t : ℝ≥0, t ≤ T →
          P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε) ∧
        (∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
          dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε) ∧
        (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ n0 : ℕ, ∀ n, n0 ≤ n →
            ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ i, r i ≤ s) →
              ∀ h : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ, (∀ i, ‖h i‖ ≤ 1) →
                |∫ w, (f (X n t w) - f (X n s w) -
                    ∫ u in (s : ℝ)..(t : ℝ),
                      EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X n u.toNNReal w)) *
                    ∏ i, h i (X n (r i) w) ∂P n| ≤ ε) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact chain_zero a b ν μ
  · haveI : NeZero d := ⟨hd.ne'⟩
    exact chain_pos d a b ν ha hb hbounded hsym hpsd hfinite hsetwise μ

end LevyENC

end

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal BoundedContinuousFunction

theorem solution (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Measurable a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpsd : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ωs : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ωs n)),
      letI := mΩ
      ∃ (P : ∀ n, Measure (Ωs n)) (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d)),
        (∀ n, IsProbabilityMeasure (P n)) ∧
        (∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2)) ∧
        (∀ n, Measure.map (X n 0) (P n) = μ) ∧
        (∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ t : ℝ≥0, t ≤ T →
          P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε) ∧
        (∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
          dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε) ∧
        (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ n0 : ℕ, ∀ n, n0 ≤ n →
            ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ i, r i ≤ s) →
              ∀ h : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ, (∀ i, ‖h i‖ ≤ 1) →
                |∫ w, (f (X n t w) - f (X n s w) -
                    ∫ u in (s : ℝ)..(t : ℝ),
                      EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X n u.toNNReal w)) *
                    ∏ i, h i (X n (r i) w) ∂P n| ≤ ε) :=
  LevyENC.chain_all d a b ν ha hb hbounded hsym hpsd hfinite hsetwise μ
