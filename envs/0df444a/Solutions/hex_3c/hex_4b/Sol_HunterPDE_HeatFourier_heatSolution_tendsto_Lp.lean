-- Prove2me | solution 1 for HunterPDE.HeatFourier.heatSolution_tendsto_Lp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:59:58.810707+00:00
-- url     : https://prove2.me/submissions/fd2af3c1-dca3-47bf-8ae1-9965558209ba

import Mathlib
import Theorems.hex_3c.hex_7f.Thm_HunterPDE_HeatFourier_heatKernel_heat_equation
import Theorems.hex_8e.hex_ae.Thm_MeasureTheory_contDiffOn_integral_of_locally_dominated
import Theorems.hex_d0.hex_31.Thm_MeasureTheory_eLpNorm_integral_le_lintegral
import Theorems.hex_66.hex_93.Thm_BookProof_MollifierL2_tendsto_translate_Lp

open MeasureTheory Filter Topology
open scoped ENNReal

namespace HeatLpAux

variable {n : ℕ}

/-- Gaussian-type weight `exp(α|y| - β|y|²)(1+|y|)^m`. -/
noncomputable def gaussW (α β : ℝ) (m : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (α * ‖y‖ - β * ‖y‖ ^ 2) * (1 + ‖y‖) ^ m

lemma gaussW_nonneg (α β : ℝ) (m : ℕ) (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ gaussW α β m y := by
  unfold gaussW; positivity

lemma continuous_gaussW (α β : ℝ) (m : ℕ) :
    Continuous (gaussW (n := n) α β m) := by
  unfold gaussW; fun_prop

lemma gaussW_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (m : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    gaussW α β m y ≤ (m.factorial * Real.exp (1 + (α + 1) ^ 2 / (2 * β))) *
      Real.exp (-(β / 2) * ‖y‖ ^ 2) := by
  unfold gaussW
  set r := ‖y‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg y
  have h1 : (1 + r) ^ m ≤ m.factorial * Real.exp (1 + r) := by
    have := Real.pow_div_factorial_le_exp (1 + r) (show 0 ≤ 1 + r by linarith) m
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    rw [div_le_iff₀ hf] at this
    linarith
  have h2 : α * r - β * r ^ 2 + (1 + r) ≤ (1 + (α + 1) ^ 2 / (2 * β)) + (-(β / 2) * r ^ 2) := by
    have : (α + 1) * r - β / 2 * r ^ 2 ≤ (α + 1) ^ 2 / (2 * β) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (β * r - (α + 1))]
    nlinarith
  calc Real.exp (α * r - β * r ^ 2) * (1 + r) ^ m
      ≤ Real.exp (α * r - β * r ^ 2) * (m.factorial * Real.exp (1 + r)) := by gcongr
    _ = m.factorial * Real.exp (α * r - β * r ^ 2 + (1 + r)) := by
        rw [Real.exp_add (α * r - β * r ^ 2)]; ring
    _ ≤ m.factorial * Real.exp ((1 + (α + 1) ^ 2 / (2 * β)) + (-(β / 2) * r ^ 2)) := by
        gcongr
    _ = _ := by rw [Real.exp_add]; ring

lemma integrable_gauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-c * ‖y‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin n))
    (b := (c : ℂ)) (by simpa using hc) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [zero_mul, add_zero]
  rw [Complex.norm_exp]
  simp [← Complex.ofReal_pow]

lemma memLp_gauss {c : ℝ} (hc : 0 < c) (q : ℝ≥0∞) :
    MemLp (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-c * ‖y‖ ^ 2)) q := by
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-c * ‖y‖ ^ 2))
      volume := by fun_prop
  rcases eq_or_ne q 0 with rfl | hq0
  · exact memLp_zero_iff_aestronglyMeasurable.2 hmeas
  rcases eq_or_ne q ⊤ with rfl | hqt
  · refine memLp_top_of_bound hmeas 1 (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [sq_nonneg ‖y‖]
  rw [← integrable_norm_rpow_iff hmeas hq0 hqt]
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  refine (integrable_gauss (n := n) (c := c * q.toReal) (by positivity)).congr
    (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
  ring_nf

lemma memLp_gaussW {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (m : ℕ) (q : ℝ≥0∞) :
    MemLp (gaussW (n := n) α β m) q := by
  refine ((memLp_gauss (n := n) (c := β / 2) (by positivity) q).const_mul
    (m.factorial * Real.exp (1 + (α + 1) ^ 2 / (2 * β)))).of_le
    (continuous_gaussW α β m).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gaussW_nonneg _ _ _ _),
    abs_of_nonneg (by positivity)]
  exact gaussW_le hα hβ m y

lemma tendsto_gaussW {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (m : ℕ) :
    Tendsto (gaussW (n := n) α β m) (cocompact _) (𝓝 0) := by
  have h1 : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-(β / 2) * ‖y‖ ^ 2))
      (cocompact _) (𝓝 0) := by
    have : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖) (cocompact _) atTop :=
      tendsto_norm_cocompact_atTop
    have h2 : Tendsto (fun r : ℝ => -(β / 2) * r ^ 2) atTop atBot := by
      apply Tendsto.const_mul_atTop_of_neg (by linarith)
      exact tendsto_pow_atTop (by norm_num)
    exact Real.tendsto_exp_atBot.comp (h2.comp this)
  have h3 := h1.const_mul (m.factorial * Real.exp (1 + (α + 1) ^ 2 / (2 * β)))
  rw [mul_zero] at h3
  exact squeeze_zero (fun y => gaussW_nonneg _ _ _ _) (fun y => gaussW_le hα hβ m y) h3

/-- Hölder: `gaussW · |f|` is integrable for `f ∈ Lᵖ`, `1 ≤ p`. -/
lemma integrable_gaussW_mul {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume) :
    Integrable (fun y => gaussW α β m y * f y) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hg := memLp_gaussW (n := n) hα hβ m p.conjExponent
  exact (hg.integrable_mul hf)

end HeatLpAux

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace HeatLpAux
open HunterPDE.HeatFourier

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- the heat kernel as a function on `ℝⁿ × ℝ` -/
noncomputable def Kp (n : ℕ) (z : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ := heatKernel n z.1 z.2

/-- the open half space `ℝⁿ × (0,∞)` -/
def Uh (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Set.univ ×ˢ Set.Ioi 0

lemma isOpen_Uh : IsOpen (Uh n) := isOpen_univ.prod isOpen_Ioi

lemma contDiffOn_Kp : ContDiffOn ℝ ∞ (Kp n) (Uh n) := (heatKernel_heat_equation n).1

/-- the change of variables `(x,t) ↦ (x/(2t), 1/(4t))` -/
noncomputable def Phi (z : EuclideanSpace ℝ (Fin n) × ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
  ((2 * z.2)⁻¹ • z.1, (4 * z.2)⁻¹)

lemma contDiffOn_Phi : ContDiffOn ℝ ∞ (Phi (n := n)) (Uh n) := by
  have h2 : ∀ z ∈ Uh n, (2 * z.2) ≠ 0 := fun z hz => by
    have : 0 < z.2 := hz.2
    positivity
  have h4 : ∀ z ∈ Uh n, (4 * z.2) ≠ 0 := fun z hz => by
    have : 0 < z.2 := hz.2
    positivity
  unfold Phi
  refine ContDiffOn.prodMk ?_ ?_
  · have h1 : ContDiffOn ℝ ∞ (fun z : E × ℝ => (2 * z.2)⁻¹) (Uh n) :=
      ((contDiffOn_const (c := (2 : ℝ))).mul contDiffOn_snd).inv h2
    exact h1.smul contDiffOn_fst
  · exact ((contDiffOn_const (c := (4 : ℝ))).mul contDiffOn_snd).inv h4

/-- the linear form `(ξ, s) ↦ ⟨y, ξ⟩ - s |y|²` -/
noncomputable def Ly (y : EuclideanSpace ℝ (Fin n)) : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
  (innerSL ℝ y).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) -
    (‖y‖ ^ 2) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ

lemma Ly_apply (y : E) (w : E × ℝ) : Ly y w = inner ℝ y w.1 - ‖y‖ ^ 2 * w.2 := by
  simp [Ly]

lemma norm_Ly_le (y : E) : ‖Ly y‖ ≤ (1 + ‖y‖) ^ 2 := by
  unfold Ly
  calc ‖(innerSL ℝ y).comp (ContinuousLinearMap.fst ℝ E ℝ) - (‖y‖ ^ 2) • ContinuousLinearMap.snd ℝ E ℝ‖
      ≤ ‖(innerSL ℝ y).comp (ContinuousLinearMap.fst ℝ E ℝ)‖ +
        ‖(‖y‖ ^ 2) • ContinuousLinearMap.snd ℝ E ℝ‖ := norm_sub_le _ _
    _ ≤ ‖y‖ * 1 + ‖y‖ ^ 2 * 1 := by
        gcongr
        · calc _ ≤ ‖innerSL ℝ y‖ * ‖ContinuousLinearMap.fst ℝ E ℝ‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖y‖ * 1 := by
                rw [innerSL_apply_norm]
                gcongr
                exact ContinuousLinearMap.norm_fst_le ℝ E ℝ
        · rw [norm_smul]
          simp only [norm_pow, norm_norm]
          gcongr
          exact ContinuousLinearMap.norm_snd_le ℝ E ℝ
    _ ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]

lemma Kp_sub_eq (y : E) (z : E × ℝ) :
    Kp n (z - (y, 0)) = Kp n z * Real.exp (Ly y (Phi z)) := by
  obtain ⟨x, t⟩ := z
  simp only [Kp, heatKernel, Prod.mk_sub_mk, sub_zero, Ly_apply, Phi]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · field_simp
    ring

lemma norm_iteratedFDeriv_exp (i : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ i Real.exp s‖ = Real.exp s := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- Uniform bound for derivatives of a function smooth on `Uh n` over a compact subset. -/
lemma exists_bound_iteratedFDerivWithin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E × ℝ → F} (hh : ContDiffOn ℝ ∞ h (Uh n)) {K : Set (E × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ Uh n) (k : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ i ≤ k, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ i h (Uh n) z‖ ≤ A := by
  have : ∀ i : ℕ, ∃ A, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ i h (Uh n) z‖ ≤ A := fun i =>
    hK.exists_bound_of_continuousOn
      ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        isOpen_Uh.uniqueDiffOn).mono hKU)
  choose A hA using this
  refine ⟨∑ i ∈ Finset.range (k + 1), |A i|, Finset.sum_nonneg fun i _ => abs_nonneg _,
    fun i hi z hz => ?_⟩
  calc _ ≤ A i := hA i z hz
    _ ≤ |A i| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun i => |A i|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))


lemma contDiffOn_LyPhi (y : E) : ContDiffOn ℝ ∞ (fun z => Ly y (Phi z)) (Uh n) :=
  (Ly y).contDiff.comp_contDiffOn contDiffOn_Phi

lemma contDiffOn_expLyPhi (y : E) :
    ContDiffOn ℝ ∞ (fun z => Real.exp (Ly y (Phi z))) (Uh n) :=
  Real.contDiff_exp.comp_contDiffOn (contDiffOn_LyPhi y)

lemma mem_Uh_of_mem_closedBall {x0 : E} {t0 : ℝ} (ht0 : 0 < t0) {z : E × ℝ}
    (hz : z ∈ Metric.closedBall (x0, t0) (min 1 (t0 / 2))) :
    ‖z.1‖ ≤ ‖x0‖ + 1 ∧ t0 / 2 ≤ z.2 ∧ z.2 ≤ 3 * t0 / 2 := by
  rw [Metric.mem_closedBall, Prod.dist_eq] at hz
  have h1 : dist z.1 x0 ≤ 1 := (le_max_left _ _).trans (hz.trans (min_le_left _ _))
  have h2 : dist z.2 t0 ≤ t0 / 2 := (le_max_right _ _).trans (hz.trans (min_le_right _ _))
  rw [Real.dist_eq, abs_le] at h2
  refine ⟨?_, by linarith, by linarith⟩
  have := norm_le_norm_add_norm_sub' z.1 x0
  rw [dist_eq_norm] at h1
  linarith

theorem kernel_deriv_bound (k : ℕ) (z0 : E × ℝ) (hz0 : z0 ∈ Uh n) :
    ∃ ε > 0, ∃ C α β : ℝ, 0 ≤ α ∧ 0 < β ∧ Metric.ball z0 ε ⊆ Uh n ∧
      ∀ z ∈ Metric.ball z0 ε, ∀ y : E,
        ‖iteratedFDeriv ℝ k (fun z => Kp n (z - (y, 0))) z‖ ≤ C * gaussW α β (2 * k) y := by
  obtain ⟨x0, t0⟩ := z0
  have ht0 : 0 < t0 := hz0.2
  set r := min 1 (t0 / 2) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  set K := Metric.closedBall (x0, t0) r with hK
  have hKU : K ⊆ Uh n := fun z hz => by
    have := mem_Uh_of_mem_closedBall ht0 hz
    exact ⟨Set.mem_univ _, show 0 < z.2 by linarith⟩
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨A, hA0, hA⟩ := exists_bound_iteratedFDerivWithin contDiffOn_Kp hKc hKU k
  obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedFDerivWithin contDiffOn_Phi hKc hKU k
  set M' := max M 1 with hM'
  have hM'1 : 1 ≤ M' := le_max_right _ _
  refine ⟨r, hr0, 2 ^ k * A * k.factorial * M' ^ k, (‖x0‖ + 1) / t0, 1 / (6 * t0),
    by positivity, by positivity, Metric.ball_subset_closedBall.trans hKU, ?_⟩
  intro z hz y
  have hzK : z ∈ K := Metric.ball_subset_closedBall hz
  have hzU : z ∈ Uh n := hKU hzK
  obtain ⟨hx, ht1, ht2⟩ := mem_Uh_of_mem_closedBall ht0 hzK
  have heq : (fun z => Kp n (z - (y, 0))) = fun z => Kp n z * Real.exp (Ly y (Phi z)) :=
    funext fun z => Kp_sub_eq y z
  rw [heq, ← iteratedFDerivWithin_of_isOpen k isOpen_Uh hzU]
  set D := M' * (1 + ‖y‖) ^ 2 with hD
  have hD1 : 1 ≤ D := by
    have : 1 ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg y])
    nlinarith
  set ex := Real.exp (Ly y (Phi z)) with hex
  -- Faa di Bruno
  have hfdb : ∀ j ≤ k, ‖iteratedFDerivWithin ℝ j (fun z => Real.exp (Ly y (Phi z))) (Uh n) z‖ ≤
      j.factorial * ex * D ^ j := by
    intro j hj
    have := norm_iteratedFDerivWithin_comp_le (g := Real.exp) (f := fun z => Ly y (Phi z))
      (n := j) (s := Uh n) (t := Set.univ) (N := ∞) Real.contDiff_exp.contDiffOn
      (contDiffOn_LyPhi y) (by exact_mod_cast le_top) uniqueDiffOn_univ
      isOpen_Uh.uniqueDiffOn (Set.mapsTo_univ _ _) hzU (C := ex) (D := D) ?_ ?_
    · exact this
    · intro i _
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_exp]
    · intro i hi1 hij
      have hcomp : iteratedFDerivWithin ℝ i (fun z => Ly y (Phi z)) (Uh n) z =
          (Ly y).compContinuousMultilinearMap (iteratedFDerivWithin ℝ i Phi (Uh n) z) :=
        (Ly y).iteratedFDerivWithin_comp_left (contDiffOn_Phi z hzU) isOpen_Uh.uniqueDiffOn hzU
          (by exact_mod_cast le_top)
      rw [hcomp]
      calc _ ≤ ‖Ly y‖ * ‖iteratedFDerivWithin ℝ i Phi (Uh n) z‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ (1 + ‖y‖) ^ 2 * M' := by
            gcongr
            · exact norm_Ly_le y
            · exact (hM i (hij.trans hj) z hzK).trans (le_max_left _ _)
        _ = D := by rw [hD]; ring
        _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  -- Leibniz
  have hleib := norm_iteratedFDerivWithin_mul_le (N := ∞) contDiffOn_Kp (contDiffOn_expLyPhi y)
    isOpen_Uh.uniqueDiffOn hzU (n := k) (by exact_mod_cast le_top)
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (Kp n) (Uh n) z‖ *
        ‖iteratedFDerivWithin ℝ (k - i) (fun z => Real.exp (Ly y (Phi z))) (Uh n) z‖ ≤
      (k.choose i : ℝ) * (A * (k.factorial * ex * D ^ k)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hA i hik z hzK
    have h2 := hfdb (k - i) (Nat.sub_le _ _)
    have h3 : ((k - i).factorial : ℝ) ≤ k.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le _ _)
    have h4 : D ^ (k - i) ≤ D ^ k := pow_le_pow_right₀ hD1 (Nat.sub_le _ _)
    have hex0 : 0 ≤ ex := (Real.exp_pos _).le
    have h5 : ‖iteratedFDerivWithin ℝ (k - i) (fun z => Real.exp (Ly y (Phi z))) (Uh n) z‖ ≤
        k.factorial * ex * D ^ k := h2.trans (by gcongr)
    calc _ ≤ (k.choose i : ℝ) * A * (k.factorial * ex * D ^ k) := by gcongr
      _ = _ := by ring
  have hsum := (hleib.trans (Finset.sum_le_sum hterm))
  rw [← Finset.sum_mul] at hsum
  have hchoose : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [hchoose] at hsum
  -- bound on the exponential
  have hexb : ex ≤ Real.exp ((‖x0‖ + 1) / t0 * ‖y‖ - 1 / (6 * t0) * ‖y‖ ^ 2) := by
    rw [hex]
    apply Real.exp_le_exp.2
    obtain ⟨x, t⟩ := z
    simp only at hx ht1 ht2
    rw [Ly_apply]
    simp only [Phi]
    rw [real_inner_smul_right]
    have ht : 0 < t := by linarith
    have hin : inner ℝ y x ≤ ‖y‖ * (‖x0‖ + 1) :=
      (real_inner_le_norm y x).trans (by gcongr)
    have h1 : (2 * t)⁻¹ * inner ℝ y x ≤ (‖x0‖ + 1) / t0 * ‖y‖ := by
      have hinv : (2 * t)⁻¹ ≤ 1 / t0 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le ht0 (by linarith)
      have hP : 0 ≤ ‖y‖ * (‖x0‖ + 1) := by positivity
      calc (2 * t)⁻¹ * inner ℝ y x ≤ (2 * t)⁻¹ * (‖y‖ * (‖x0‖ + 1)) :=
            mul_le_mul_of_nonneg_left hin (by positivity)
        _ ≤ 1 / t0 * (‖y‖ * (‖x0‖ + 1)) := mul_le_mul_of_nonneg_right hinv hP
        _ = _ := by ring
    have h2 : 1 / (6 * t0) * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 * (4 * t)⁻¹ := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      rw [mul_assoc, inv_mul_eq_div]
      have : (6 * t0) / (4 * t) ≥ 1 := by rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith
      nlinarith [sq_nonneg ‖y‖]
    linarith
  calc _ ≤ 2 ^ k * (A * (k.factorial * ex * D ^ k)) := hsum
    _ ≤ 2 ^ k * (A * (k.factorial * Real.exp ((‖x0‖ + 1) / t0 * ‖y‖ - 1 / (6 * t0) * ‖y‖ ^ 2) *
          D ^ k)) := by gcongr
    _ = _ := by
        rw [hD, gaussW, mul_pow, ← pow_mul, mul_comm 2 k]
        ring

end HeatLpAux

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace HeatLpAux
open HunterPDE.HeatFourier

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

lemma sub_mem_Uh {z : E × ℝ} (hz : z ∈ Uh n) (y : E) : z - (y, 0) ∈ Uh n :=
  ⟨Set.mem_univ _, by simpa using hz.2⟩

lemma heatKernel_eq_Kp (z : E × ℝ) (y : E) : heatKernel n (z.1 - y) z.2 = Kp n (z - (y, 0)) := by
  simp [Kp]

lemma contDiffOn_Kp_sub (y : E) : ContDiffOn ℝ ∞ (fun z : E × ℝ => Kp n (z - (y, 0))) (Uh n) :=
  contDiffOn_Kp.comp (contDiff_id.sub contDiff_const).contDiffOn fun z hz => sub_mem_Uh hz y

lemma continuousOn_iteratedFDeriv_Kp (k : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ k (Kp n)) (Uh n) := by
  have h := contDiffOn_Kp.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
    (isOpen_Uh (n := n)).uniqueDiffOn
  exact h.congr fun z hz => (iteratedFDerivWithin_of_isOpen k isOpen_Uh hz).symm

lemma iteratedFDeriv_g (f : E → ℝ) (k : ℕ) (y : E) {z : E × ℝ} (hz : z ∈ Uh n) :
    iteratedFDeriv ℝ k (fun z : E × ℝ => heatKernel n (z.1 - y) z.2 * f y) z =
      f y • iteratedFDeriv ℝ k (Kp n) (z - (y, 0)) := by
  have hfun : (fun z : E × ℝ => heatKernel n (z.1 - y) z.2 * f y) =
      f y • (fun z : E × ℝ => Kp n (z - (y, 0))) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, heatKernel_eq_Kp]
    ring
  rw [hfun, iteratedFDeriv_const_smul_apply, iteratedFDeriv_comp_sub]
  exact ((contDiffOn_Kp_sub y).contDiffAt (isOpen_Uh.mem_nhds hz)).of_le
    (by exact_mod_cast le_top)

theorem heat_smooth_package {p : ℝ≥0∞} (hp : 1 ≤ p) (f : E → ℝ) (hf : MemLp f p volume) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ => heatSolution n f z.1 z.2) (Uh n) ∧
    (∀ (k : ℕ), ∀ z ∈ Uh n,
      Integrable (fun y => f y • iteratedFDeriv ℝ k (Kp n) (z - (y, 0)))) ∧
    (∀ (k : ℕ), ∀ z ∈ Uh n, iteratedFDeriv ℝ k (fun z : E × ℝ => heatSolution n f z.1 z.2) z =
      ∫ y, f y • iteratedFDeriv ℝ k (Kp n) (z - (y, 0))) := by
  set g : E × ℝ → E → ℝ := fun z y => heatKernel n (z.1 - y) z.2 * f y with hg
  have hu : (fun z : E × ℝ => heatSolution n f z.1 z.2) = fun z => ∫ y, g z y := rfl
  have hsmooth : ∀ y, ContDiffOn ℝ ∞ (fun z => g z y) (Uh n) := by
    intro y
    have : (fun z => g z y) = fun z => Kp n (z - (y, 0)) * f y := by
      funext z; simp only [hg, heatKernel_eq_Kp]
    rw [this]
    exact (contDiffOn_Kp_sub y).mul contDiffOn_const
  have hmeas : ∀ (k : ℕ), ∀ z ∈ Uh n,
      AEStronglyMeasurable (fun y => iteratedFDeriv ℝ k (fun z => g z y) z) volume := by
    intro k z hz
    have : (fun y => iteratedFDeriv ℝ k (fun z => g z y) z) =
        fun y => f y • iteratedFDeriv ℝ k (Kp n) (z - (y, 0)) :=
      funext fun y => iteratedFDeriv_g f k y hz
    rw [this]
    have hc : Continuous (fun y : E => iteratedFDeriv ℝ k (Kp n) (z - (y, 0))) :=
      (continuousOn_iteratedFDeriv_Kp k).comp_continuous (by fun_prop) fun y => sub_mem_Uh hz y
    exact hf.aestronglyMeasurable.smul hc.aestronglyMeasurable
  have hdom : ∀ (k : ℕ), ∀ z ∈ Uh n, ∃ ε > 0, ∃ b : E → ℝ, Integrable b ∧
      ∀ᵐ y, ∀ z' ∈ Metric.ball z ε, ‖iteratedFDeriv ℝ k (fun z => g z y) z'‖ ≤ b y := by
    intro k z hz
    obtain ⟨ε, hε, C, α, β, hα, hβ, hball, hbd⟩ := kernel_deriv_bound (n := n) k z hz
    refine ⟨ε, hε, fun y => C * (gaussW α β (2 * k) y * ‖f y‖),
      ((integrable_gaussW_mul hα hβ (2 * k) hp hf.norm).const_mul C), ?_⟩
    refine Filter.Eventually.of_forall fun y z' hz' => ?_
    rw [iteratedFDeriv_g f k y (hball hz'), norm_smul, ← iteratedFDeriv_comp_sub]
    have := hbd z' hz' y
    have h0 : 0 ≤ ‖f y‖ := norm_nonneg _
    calc ‖f y‖ * ‖iteratedFDeriv ℝ k (fun z => Kp n (z - (y, 0))) z'‖
        ≤ ‖f y‖ * (C * gaussW α β (2 * k) y) := mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  obtain ⟨h1, h2, h3⟩ := MeasureTheory.contDiffOn_integral_of_locally_dominated isOpen_Uh g hsmooth hmeas hdom
  refine ⟨hu ▸ h1, ?_, ?_⟩
  · intro k z hz
    have := h2 k z hz
    rwa [show (fun y => iteratedFDeriv ℝ k (fun z => g z y) z) =
        fun y => f y • iteratedFDeriv ℝ k (Kp n) (z - (y, 0)) from
      funext fun y => iteratedFDeriv_g f k y hz] at this
  · intro k z hz
    rw [hu, h3 k z hz]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => iteratedFDeriv_g f k y hz)

end HeatLpAux

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

namespace HeatLpAux
open HunterPDE.HeatFourier

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

lemma deriv_slice_eq {h : E × ℝ → ℝ} {x : E} {t : ℝ} (hd : DifferentiableAt ℝ h (x, t)) :
    deriv (fun s => h (x, s)) t = iteratedFDeriv ℝ 1 h (x, t) (fun _ => ((0 : E), (1 : ℝ))) := by
  rw [iteratedFDeriv_one_apply]
  have hp : HasDerivAt (fun s : ℝ => ((x : E), s)) ((0 : E), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hd.hasFDerivAt.comp_hasDerivAt t hp).deriv

lemma iteratedFDeriv_slice {h : E × ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Uh n)) {x : E} {t : ℝ}
    (ht : 0 < t) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y => h (y, t)) x =
      (iteratedFDeriv ℝ k h (x, t)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ E ℝ := by
  set S : Set (E × ℝ) := Set.univ ×ˢ Set.Ioi (-t) with hS
  have hSo : IsOpen S := isOpen_univ.prod isOpen_Ioi
  set h' : E × ℝ → ℝ := fun w => h (w + ((0 : E), t)) with hh'
  have hh'S : ContDiffOn ℝ ∞ h' S := by
    refine hh.comp (contDiff_id.add contDiff_const).contDiffOn fun w hw => ?_
    refine ⟨Set.mem_univ _, ?_⟩
    have : -t < w.2 := hw.2
    show 0 < w.2 + t
    linarith
  have hpre : (ContinuousLinearMap.inl ℝ E ℝ) ⁻¹' S = Set.univ := by
    ext y; simp [hS, ht]
  have hfun : (fun y => h (y, t)) = h' ∘ (ContinuousLinearMap.inl ℝ E ℝ) := by
    funext y; simp [hh']
  have hx : (ContinuousLinearMap.inl ℝ E ℝ) x ∈ S := by simp [hS, ht]
  have := (ContinuousLinearMap.inl ℝ E ℝ).iteratedFDerivWithin_comp_right hh'S hSo.uniqueDiffOn
    (by rw [hpre]; exact uniqueDiffOn_univ) hx (i := k) (by exact_mod_cast le_top)
  rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen k hSo hx] at this
  rw [hfun, this, hh', iteratedFDeriv_comp_add_right]
  simp

lemma laplacian_slice_eq {h : E × ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Uh n)) {x : E} {t : ℝ}
    (ht : 0 < t) :
    Δ (fun y => h (y, t)) x = ∑ i, iteratedFDeriv ℝ 2 h (x, t)
      ![((stdOrthonormalBasis ℝ E) i, (0 : ℝ)), ((stdOrthonormalBasis ℝ E) i, (0 : ℝ))] := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_slice hh ht 2, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext j : 1
  fin_cases j <;> simp


lemma heatKernel_eq_Kp' (x y : E) (t : ℝ) : heatKernel n (x - y) t = Kp n ((x, t) - (y, 0)) := by
  simp [Kp]

theorem heat_integrable {p : ℝ≥0∞} (hp : 1 ≤ p) (f : E → ℝ) (hf : MemLp f p volume) (x : E)
    (t : ℝ) (ht : 0 < t) : Integrable (fun y => heatKernel n (x - y) t * f y) := by
  have hz : ((x, t) : E × ℝ) ∈ Uh n := ⟨Set.mem_univ _, ht⟩
  have h := (heat_smooth_package hp f hf).2.1 0 (x, t) hz
  refine h.norm.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · have hc : Continuous (fun y : E => heatKernel n (x - y) t) := by
      have : (fun y : E => heatKernel n (x - y) t) = fun y => Kp n ((x, t) - (y, 0)) :=
        funext fun y => heatKernel_eq_Kp' x y t
      rw [this]
      exact (contDiffOn_Kp.continuousOn).comp_continuous (by fun_prop) (fun y => sub_mem_Uh hz y)
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · rw [norm_smul, norm_iteratedFDeriv_zero, heatKernel_eq_Kp' x y t, norm_mul, mul_comm]

theorem heat_eq {p : ℝ≥0∞} (hp : 1 ≤ p) (f : E → ℝ) (hf : MemLp f p volume) (x : E)
    (t : ℝ) (ht : 0 < t) :
    deriv (fun s : ℝ => heatSolution n f x s) t = Δ (fun y => heatSolution n f y t) x := by
  obtain ⟨hs, hint, hform⟩ := heat_smooth_package hp f hf
  have hz : ((x, t) : E × ℝ) ∈ Uh n := ⟨Set.mem_univ _, ht⟩
  set u := fun z : E × ℝ => heatSolution n f z.1 z.2 with hu
  have hd : DifferentiableAt ℝ u (x, t) :=
    (hs.contDiffAt (isOpen_Uh.mem_nhds hz)).differentiableAt (by simp)
  have e1 : deriv (fun s => heatSolution n f x s) t = deriv (fun s => u (x, s)) t := rfl
  have e2 : Δ (fun y => heatSolution n f y t) x = Δ (fun y => u (y, t)) x := rfl
  rw [e1, e2, deriv_slice_eq hd, laplacian_slice_eq hs ht, hform 1 _ hz, hform 2 _ hz,
    ContinuousMultilinearMap.integral_apply (hint 1 _ hz)]
  simp_rw [ContinuousMultilinearMap.integral_apply (hint 2 _ hz)]
  have hi : ∀ i, Integrable (fun y : E => (f y • iteratedFDeriv ℝ 2 (Kp n) ((x, t) - (y, 0)))
      ![((stdOrthonormalBasis ℝ E) i, (0 : ℝ)), ((stdOrthonormalBasis ℝ E) i, (0 : ℝ))]) := fun i =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E × ℝ) ℝ _).integrable_comp (hint 2 _ hz)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, Prod.mk_sub_mk, sub_zero]
  rw [← Finset.mul_sum]
  congr 1
  have hK : deriv (fun s => Kp n (x - y, s)) t = Δ (fun y' => Kp n (y', t)) (x - y) :=
    (heatKernel_heat_equation n).2 (x - y) t ht
  have hzK : ((x - y, t) : E × ℝ) ∈ Uh n := ⟨Set.mem_univ _, ht⟩
  have hdK : DifferentiableAt ℝ (Kp n) (x - y, t) :=
    (contDiffOn_Kp.contDiffAt (isOpen_Uh.mem_nhds hzK)).differentiableAt (by simp)
  rw [deriv_slice_eq hdK, laplacian_slice_eq contDiffOn_Kp ht] at hK
  exact hK

end HeatLpAux

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace HeatLpAux
open HunterPDE.HeatFourier

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

lemma heatKernel_nonneg (w : E) {t : ℝ} (ht : 0 < t) : 0 ≤ heatKernel n w t := by
  unfold heatKernel; positivity

lemma heatKernel_eq_mul (w : E) (t : ℝ) :
    heatKernel n w t = 1 / (4 * Real.pi * t) ^ ((n : ℝ) / 2) *
      Real.exp (-(1 / (4 * t)) * ‖w‖ ^ 2) := by
  unfold heatKernel
  congr 2
  ring

lemma integral_heatKernel_one {t : ℝ} (ht : 0 < t) : ∫ w : E, heatKernel n w t = 1 := by
  simp_rw [heatKernel_eq_mul]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), finrank_euclideanSpace_fin]
  have : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
  rw [this]
  have hpos : 0 < (4 * Real.pi * t) ^ ((n : ℝ) / 2) := by positivity
  field_simp

lemma integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (fun w : E => heatKernel n w t) := by
  simp_rw [heatKernel_eq_mul]
  exact (integrable_gauss (n := n) (c := 1 / (4 * t)) (by positivity)).const_mul _

lemma heatKernel_tail {δ : ℝ} (w : E) (hw : δ ≤ ‖w‖) (hδ : 0 ≤ δ) {t : ℝ} (ht : 0 < t) :
    heatKernel n w t ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t)) *
      heatKernel n w (2 * t) := by
  unfold heatKernel
  have h4 : (4 * Real.pi * (2 * t)) ^ ((n : ℝ) / 2) =
      (2 : ℝ) ^ ((n : ℝ) / 2) * (4 * Real.pi * t) ^ ((n : ℝ) / 2) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    ring_nf
  rw [h4]
  have hA : 0 < (4 * Real.pi * t) ^ ((n : ℝ) / 2) := by positivity
  have hB : 0 < (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  have hexp : Real.exp (-‖w‖ ^ 2 / (4 * t)) ≤
      Real.exp (-δ ^ 2 / (8 * t)) * Real.exp (-‖w‖ ^ 2 / (4 * (2 * t))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hδw : δ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hδ hw 2
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [sq_nonneg t, mul_pos ht ht]
  calc 1 / (4 * Real.pi * t) ^ ((n : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * t))
      ≤ 1 / (4 * Real.pi * t) ^ ((n : ℝ) / 2) *
        (Real.exp (-δ ^ 2 / (8 * t)) * Real.exp (-‖w‖ ^ 2 / (4 * (2 * t)))) := by gcongr
    _ = _ := by field_simp


lemma heatSolution_sub_eq {p : ℝ≥0∞} (hp : 1 ≤ p) (f : E → ℝ) (hf : MemLp f p volume)
    {t : ℝ} (ht : 0 < t) (x : E) :
    heatSolution n f x t - f x = ∫ w, heatKernel n w t * (f (x - w) - f x) := by
  have h1 : heatSolution n f x t = ∫ w, heatKernel n w t * f (x - w) := by
    unfold heatSolution
    rw [← integral_sub_left_eq_self (fun y => heatKernel n (x - y) t * f y) volume x]
    simp
  have h2 : f x = ∫ w, heatKernel n w t * f x := by
    rw [integral_mul_const, integral_heatKernel_one ht, one_mul]
  have hi1 : Integrable (fun w => heatKernel n w t * f (x - w)) := by
    have := (heat_integrable hp f hf x t ht).comp_sub_left x
    simpa using this
  have hi2 : Integrable (fun w => heatKernel n w t * f x) :=
    (integrable_heatKernel ht).mul_const _
  rw [h1]
  conv_lhs => rw [h2]
  rw [← integral_sub hi1 hi2]
  simp_rw [mul_sub]

theorem heat_Lp_conv {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (f : E → ℝ) (hf : MemLp f p volume) :
    Tendsto (fun t : ℝ => eLpNorm (fun x => heatSolution n f x t - f x) p volume)
      (𝓝[>] 0) (𝓝 0) := by
  set φ : E → ℝ≥0∞ := fun w => eLpNorm (fun x => f (x - w) - f x) p volume with hφ
  -- Minkowski
  have hmink : ∀ t : ℝ, 0 < t → eLpNorm (fun x => heatSolution n f x t - f x) p volume ≤
      ∫⁻ w, ENNReal.ofReal (heatKernel n w t) * φ w := by
    intro t ht
    have hcont : Continuous (fun w : E => heatKernel n w t) := by
      unfold heatKernel; fun_prop
    set F : E → E → ℝ := fun x w => heatKernel n w t * (f (x - w) - f x) with hF
    have hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun q : E × E => heatKernel n q.2 t)
          (volume.prod volume) := (hcont.comp continuous_snd).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun q : E × E => f (q.1 - q.2)) (volume.prod volume) :=
        hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_of_right_invariant volume volume)
      have h3 : AEStronglyMeasurable (fun q : E × E => f q.1) (volume.prod volume) :=
        hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst)
      exact h1.mul (h2.sub h3)
    have hFi : ∀ᵐ x ∂(volume : Measure E), Integrable (F x) volume := by
      refine Filter.Eventually.of_forall fun x => ?_
      have hi1 : Integrable (fun w => heatKernel n w t * f (x - w)) := by
        have := (heat_integrable hp f hf x t ht).comp_sub_left x
        simpa using this
      have hi2 : Integrable (fun w => heatKernel n w t * f x) :=
        (integrable_heatKernel ht).mul_const _
      refine (hi1.sub hi2).congr (Filter.Eventually.of_forall fun w => ?_)
      simp [hF, mul_sub]
    have hM := MeasureTheory.eLpNorm_integral_le_lintegral volume volume hp hpt F hFm hFi
    have heq : (fun x => heatSolution n f x t - f x) = fun x => ∫ w, F x w :=
      funext fun x => heatSolution_sub_eq hp f hf ht x
    rw [heq]
    refine hM.trans (le_of_eq (lintegral_congr fun w => ?_))
    have : (fun x => F x w) = (heatKernel n w t) • (fun x => f (x - w) - f x) := by
      funext x; simp [hF]
    rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal (heatKernel_nonneg w ht)]
  -- bound on φ
  set B := 2 * eLpNorm f p volume with hB
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top (by simp) hf.eLpNorm_ne_top
  have hφB : ∀ w, φ w ≤ B := by
    intro w
    have h1 : eLpNorm (fun x => f (x - w)) p volume = eLpNorm f p volume :=
      eLpNorm_comp_measurePreserving (g := f) hf.aestronglyMeasurable
        (measurePreserving_sub_right volume w)
    have h2 := eLpNorm_sub_le (f := fun x => f (x - w)) (g := f) (μ := volume) (p := p)
      (hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_sub_right volume w))
      hf.aestronglyMeasurable hp
    rw [h1] at h2
    simp only [hφ, hB, two_mul]
    exact h2
  have htr := BookProof.MollifierL2.tendsto_translate_Lp (μ := volume)
    (by positivity : p ≠ 0) hpt hp hf
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Filter.Eventually.of_forall fun _ => le_top
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ, hδφ⟩ := Metric.eventually_nhds_iff.1
    ((ENNReal.tendsto_nhds_zero.1 htr) (ε / 2) hε2)
  -- the tail term
  set T : ℝ → ℝ≥0∞ := fun t =>
    B * ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t))) with hT
  have hTlim : Tendsto T (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -δ ^ 2 / (8 * t)) (𝓝[>] 0) atBot := by
      have : (fun t : ℝ => -δ ^ 2 / (8 * t)) = fun t => (-(δ ^ 2 / 8)) * t⁻¹ := by
        funext t; ring
      rw [this]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by nlinarith [sq_pos_of_pos hδ])
    have h2 := ((Real.tendsto_exp_atBot.comp h1).const_mul ((2 : ℝ) ^ ((n : ℝ) / 2)))
    rw [mul_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at h3
    have h4 := ENNReal.Tendsto.const_mul h3 (Or.inr hBt)
    rw [mul_zero] at h4
    exact h4
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hTlim) (ε / 2) hε2, self_mem_nhdsWithin]
    with t hTt ht
  have ht : 0 < t := ht
  refine (hmink t ht).trans ?_
  have hpt' : ∀ w, ENNReal.ofReal (heatKernel n w t) * φ w ≤
      ENNReal.ofReal (heatKernel n w t) * (ε / 2) +
        T t * ENNReal.ofReal (heatKernel n w (2 * t)) := by
    intro w
    by_cases hw : ‖w‖ < δ
    · have : φ w ≤ ε / 2 := hδφ (by simpa using hw)
      calc _ ≤ ENNReal.ofReal (heatKernel n w t) * (ε / 2) := by gcongr
        _ ≤ _ := le_self_add
    · push Not at hw
      have htail := heatKernel_tail w hw hδ.le ht
      calc ENNReal.ofReal (heatKernel n w t) * φ w
          ≤ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-δ ^ 2 / (8 * t)) *
              heatKernel n w (2 * t)) * B := by
            gcongr
            exact hφB w
        _ = T t * ENNReal.ofReal (heatKernel n w (2 * t)) := by
            rw [ENNReal.ofReal_mul (by positivity), hT]
            ring
        _ ≤ _ := le_add_self
  have hlint : ∀ s : ℝ, 0 < s → ∫⁻ w, ENNReal.ofReal (heatKernel n w s) = 1 := by
    intro s hs
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel hs)
      (Filter.Eventually.of_forall fun w => heatKernel_nonneg w hs), integral_heatKernel_one hs,
      ENNReal.ofReal_one]
  have hmeas : ∀ s : ℝ, Measurable (fun w : E => ENNReal.ofReal (heatKernel n w s)) := by
    intro s
    refine ENNReal.measurable_ofReal.comp ?_
    unfold heatKernel
    fun_prop
  calc ∫⁻ w, ENNReal.ofReal (heatKernel n w t) * φ w
      ≤ ∫⁻ w, (ENNReal.ofReal (heatKernel n w t) * (ε / 2) +
          T t * ENNReal.ofReal (heatKernel n w (2 * t))) := lintegral_mono hpt'
    _ = (ε / 2) * 1 + T t * 1 := by
        rw [lintegral_add_left ((hmeas t).mul_const _), lintegral_mul_const _ (hmeas t),
          lintegral_const_mul _ (hmeas _), hlint t ht, hlint (2 * t) (by positivity), mul_comm]
    _ ≤ ε / 2 + ε / 2 := by rw [mul_one, mul_one]; gcongr
    _ = ε := ENNReal.add_halves ε

end HeatLpAux

open HunterPDE.HeatFourier
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian ENNReal

theorem solution (n : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : MemLp f p volume) :
    Tendsto (fun t : ℝ => eLpNorm (fun x => heatSolution n f x t - f x) p volume)
      (𝓝[>] 0) (𝓝 0) :=
  HeatLpAux.heat_Lp_conv hp hpt f hf
