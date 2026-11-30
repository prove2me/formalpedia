-- Prove2me | solution 1 for EthierKurtz.SMI.canon_fidi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:51:38.325127+00:00
-- url     : https://prove2.me/submissions/453ed2c9-99b1-4a52-9149-f6fe4a993c23

import Mathlib
import Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon
import Theorems.hex_78.hex_78.Thm_EthierKurtz_SMI_canon_approx
import Theorems.hex_a3.hex_bd.Thm_EthierKurtz_SMI_mds_fidi_clt
open MeasureTheory ProbabilityTheory Filter Complex
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace

namespace EthierKurtz.SMI.CanonFidiAux

lemma sq_integral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℝ) (hf : MemLp f 2 P) : (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  have h := variance_nonneg f P
  rw [variance_eq_sub hf] at h
  simp only [Pi.pow_apply] at h
  linarith

lemma approx_bound (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) (D : ℕ → (ℤ → ℝ) → ℝ) (hDm : ∀ k, Measurable (D k))
    (hDL2 : ∀ k, MemLp (D k) 2 μ) (ε : ℝ) (hε : 0 ≤ ε) (N₀ : ℕ)
    (hN : ∀ N, N₀ ≤ N →
        ∫ x, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun j => (∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - D k x)) ^ 2) ∂μ ≤ ε * N)
    (q : ℕ) (t : Fin q → ℝ≥0) (T : ℝ≥0) (hT : ∀ i, t i ≤ T) (n : ℕ) (hn : N₀ ≤ n + 1) :
    Integrable (fun x => ‖WithLp.toLp 2 (fun i : Fin q => canonX n (t i) x) -
        WithLp.toLp 2 (fun i : Fin q => (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
          ∑ k ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) * (t i : ℝ)⌋₊, D k x)‖) μ ∧
    ∫ x, ‖WithLp.toLp 2 (fun i : Fin q => canonX n (t i) x) -
        WithLp.toLp 2 (fun i : Fin q => (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
          ∑ k ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) * (t i : ℝ)⌋₊, D k x)‖ ∂μ
      ≤ Real.sqrt (q * ε * (T + 1)) := by
  set R : ℕ → (ℤ → ℝ) → ℝ := fun j x => ∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - D k x) with hR
  set N : ℕ := max N₀ ⌊((n + 1 : ℕ) : ℝ) * (T : ℝ)⌋₊ with hNdef
  set G : (ℤ → ℝ) → ℝ := fun x => (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    (fun j => R j x ^ 2) with hG
  set c : ℝ := (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ with hc
  set K : Fin q → ℕ := fun i => ⌊((n + 1 : ℕ) : ℝ) * (t i : ℝ)⌋₊ with hK
  set f : (ℤ → ℝ) → ℝ := fun x => ‖WithLp.toLp 2 (fun i : Fin q => canonX n (t i) x) -
        WithLp.toLp 2 (fun i : Fin q => c * ∑ k ∈ Finset.range (K i), D k x)‖ with hf
  have hRm : ∀ j, Measurable (R j) := fun j =>
    Finset.measurable_sum _ fun k _ => (measurable_pi_apply _).sub (hDm k)
  have hxL2 : ∀ k : ℤ, MemLp (fun x : ℤ → ℝ => x k) 2 μ := fun k =>
    (h.2.2.2.1 k).mono_exponent (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      exact ENNReal.ofReal_le_ofReal (by linarith [h.2.2.1]))
  have hRL2 : ∀ j, MemLp (R j) 2 μ := fun j => by
    have := memLp_finsetSum' (Finset.range j) (fun k _ => (hxL2 ((k : ℤ) + 1)).sub (hDL2 k))
    convert this using 1
    ext x; simp [hR]
  have hGm : Measurable G := by
    apply Finset.measurable_range_sup''
    intro k _
    exact (hRm k).pow_const 2
  have hGle : ∀ x, G x ≤ ∑ j ∈ Finset.range (N + 1), R j x ^ 2 := fun x =>
    Finset.sup'_le _ _ fun j hj =>
      Finset.single_le_sum (f := fun j => R j x ^ 2) (fun _ _ => sq_nonneg _) hj
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    (sq_nonneg (R 0 x)).trans (Finset.le_sup' (fun j => R j x ^ 2) (by simp))
  have hGint : Integrable G μ := by
    refine (integrable_finsetSum (Finset.range (N + 1)) fun j _ => (hRL2 j).integrable_sq).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 x)]
    simpa using hGle x
  have hKN : ∀ i, K i ≤ N := fun i => by
    refine le_trans ?_ (le_max_right _ _)
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast hT i) (by positivity))
  have hpt : ∀ x, f x ^ 2 ≤ q * ((n + 1 : ℕ) : ℝ)⁻¹ * G x := by
    intro x
    simp only [hf]
    rw [EuclideanSpace.real_norm_sq_eq]
    have : ∀ i, ((WithLp.toLp 2 (fun i : Fin q => canonX n (t i) x) -
        WithLp.toLp 2 (fun i : Fin q => c * ∑ k ∈ Finset.range (K i), D k x)) i) ^ 2
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * G x := by
      intro i
      simp only [PiLp.sub_apply, canonX]
      rw [← hc, ← mul_sub, ← Finset.sum_sub_distrib, mul_pow, hc, inv_pow,
        Real.sq_sqrt (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.le_sup' (fun j => R j x ^ 2) (Finset.mem_range.2 (Nat.lt_succ_of_le (hKN i)))
    calc _ ≤ ∑ _i : Fin q, ((n + 1 : ℕ) : ℝ)⁻¹ * G x := Finset.sum_le_sum fun i _ => this i
      _ = _ := by simp; ring
  have hfm : Measurable f := by
    simp only [hf, canonX]
    fun_prop
  have hfL2 : MemLp f 2 μ := by
    rw [memLp_two_iff_integrable_sq hfm.aestronglyMeasurable]
    refine (hGint.const_mul (q * ((n + 1 : ℕ) : ℝ)⁻¹)).mono' (hfm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt x
  refine ⟨hfL2.integrable one_le_two, ?_⟩
  have h1 := sq_integral_le μ f hfL2
  have h2 : ∫ x, f x ^ 2 ∂μ ≤ q * ((n + 1 : ℕ) : ℝ)⁻¹ * (ε * N) := by
    refine (integral_mono hfL2.integrable_sq (hGint.const_mul _) hpt).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hN N (le_max_left _ _)) (by positivity)
  have h3 : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (T + 1) := by
    rcases le_total N₀ ⌊((n + 1 : ℕ) : ℝ) * (T : ℝ)⌋₊ with hle | hle
    · rw [hNdef, max_eq_right hle]
      refine (Nat.floor_le (by positivity)).trans ?_
      nlinarith [T.2]
    · rw [hNdef, max_eq_left hle]
      have : (N₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
      nlinarith [T.2]
  have h4 : q * ((n + 1 : ℕ) : ℝ)⁻¹ * (ε * N) ≤ q * ε * (T + 1) := by
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [show q * ((n + 1 : ℕ) : ℝ)⁻¹ * (ε * N) = q * ε * ((N : ℝ) / ((n + 1 : ℕ) : ℝ)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ hpos]
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt (h1.trans (h2.trans h4)))

lemma charFun_map_sub_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (V U : Ω → E) (hV : Measurable V) (hU : Measurable U)
    (hint : Integrable (fun ω => ‖V ω - U ω‖) P) (θ : E) :
    ‖charFun (P.map V) θ - charFun (P.map U) θ‖ ≤ ‖θ‖ * ∫ ω, ‖V ω - U ω‖ ∂P := by
  rw [charFun_apply, charFun_apply, integral_map hV.aemeasurable (by fun_prop),
    integral_map hU.aemeasurable (by fun_prop)]
  have hb : ∀ W : Ω → E, Measurable W → Integrable (fun ω => exp (⟪W ω, θ⟫ * I)) P := by
    intro W hW
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
    simp [Complex.norm_exp_ofReal_mul_I]
  rw [← integral_sub (hb V hV) (hb U hU), ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) (hint.const_mul _) (ae_of_all _ fun ω => ?_))
  have : exp (⟪V ω, θ⟫ * I) - exp (⟪U ω, θ⟫ * I)
      = exp (⟪U ω, θ⟫ * I) * (exp (I * ((⟪V ω, θ⟫ - ⟪U ω, θ⟫ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]
    push_cast
    ring_nf
  simp only
  rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [← inner_sub_left, Real.norm_eq_abs, mul_comm]
  exact abs_real_inner_le_norm _ _

lemma charFun_gauss (q : ℕ) (t : Fin q → ℝ≥0) (θ : EuclideanSpace ℝ (Fin q)) :
    ∃ Q : ℝ, ∀ v : ℝ, 0 ≤ v → charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin q))
        (Matrix.of fun i j : Fin q => v * min (t i : ℝ) (t j))) θ =
      exp (-(((v * Q : ℝ) : ℂ) / 2)) := by
  refine ⟨dotProduct θ.ofLp ((Matrix.of fun i j : Fin q => min (t i : ℝ) (t j)).mulVec θ.ofLp),
    fun v hv => ?_⟩
  let I' : Finset ℝ≥0 := Finset.univ.image t
  have hS : (Matrix.of fun i j : Fin q => v * min (t i : ℝ) (t j)).PosSemidef := by
    have h := ((BrownianReal.posSemidef_covMatrix I').submatrix
      (fun i : Fin q => (⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩ : I'))).smul hv
    convert h using 1
    ext i j
    simp [BrownianReal.covMatrix]
  rw [charFun_multivariateGaussian hS]
  have : (Matrix.of fun i j : Fin q => v * min (t i : ℝ) (t j)) =
      v • (Matrix.of fun i j : Fin q => min (t i : ℝ) (t j)) := by
    ext i j; simp
  rw [this, Matrix.smul_mulVec, dotProduct_smul]
  congr 1
  simp

end EthierKurtz.SMI.CanonFidiAux

open EthierKurtz.SMI EthierKurtz.SMI.CanonFidiAux in
theorem solution (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) (q : ℕ) (t : Fin q → ℝ≥0) :
    TendstoInDistribution (fun (n : ℕ) x => WithLp.toLp 2 (fun i : Fin q => canonX n (t i) x))
      atTop id (fun _ => μ)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin q))
        (Matrix.of fun i j : Fin q => canonVar μ * min (t i : ℝ) (t j))) := by
  have hσ : 0 ≤ canonVar μ := by
    by_contra hneg
    push Not at hneg
    obtain ⟨ℱ, D, s, -, -, -, -, -, hs, -, hsσ, -⟩ :=
      canon_approx μ δ h (-canonVar μ / 2) (by linarith)
    have := (abs_le.1 hsσ).2
    linarith
  have hVm : ∀ n : ℕ, Measurable (fun x => WithLp.toLp 2 (fun i : Fin q => canonX n (t i) x)) := by
    intro n
    simp only [canonX]
    fun_prop
  refine ⟨fun n => (hVm n).aemeasurable, measurable_id.aemeasurable, ?_⟩
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro θ
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id]
  obtain ⟨Q, hQ⟩ := charFun_gauss q t θ
  rw [hQ _ hσ]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set g : ℝ → ℂ := fun v => exp (-(((v * Q : ℝ) : ℂ) / 2)) with hg
  have hgc : Continuous g := by fun_prop
  obtain ⟨η, hη, hgη⟩ := Metric.continuous_iff.1 hgc (canonVar μ) (ε / 3) (by positivity)
  set T : ℝ≥0 := ∑ i, t i with hTdef
  have hT : ∀ i, t i ≤ T := fun i =>
    Finset.single_le_sum (f := t) (fun j _ => (t j).2) (Finset.mem_univ i)
  have e2 : ∀ᶠ ε' in 𝓝 (0 : ℝ), ‖θ‖ * Real.sqrt (q * ε' * (T + 1)) < ε / 3 := by
    have hc : Continuous fun ε' : ℝ => ‖θ‖ * Real.sqrt (q * ε' * (T + 1)) := by fun_prop
    have := hc.tendsto 0
    simp only [mul_zero, zero_mul, Real.sqrt_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have e3 : ∀ᶠ ε' in 𝓝 (0 : ℝ), |ε'| < η := by
    have := (continuous_abs.tendsto (0 : ℝ))
    simp only [abs_zero] at this
    exact this.eventually (gt_mem_nhds hη)
  obtain ⟨ε', ⟨he2, he3⟩, hε'⟩ :=
    (((e2.and e3).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨ℱ, D, s, hDad, hDL2, hDid, hmds, hcent, hs, hqv, hsσ, N₀, hN₀⟩ :=
    canon_approx μ δ h ε' hε'
  have hDm : ∀ k, Measurable (D k) := fun k => (hDad k).mono (ℱ.le k) le_rfl
  have hU := mds_fidi_clt μ ℱ D hDad hDL2 hDid hmds hcent s hs hqv q t
  have hUc := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hU.tendsto θ
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hUc
  rw [hQ _ hs] at hUc
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hUc (ε / 3) (by positivity)
  refine ⟨max N1 N₀, fun n hn => ?_⟩
  have hUm : Measurable (fun x => WithLp.toLp 2 (fun i : Fin q =>
      (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
        ∑ k ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) * (t i : ℝ)⌋₊, D k x)) := by
    fun_prop
  obtain ⟨hint, hbd⟩ := approx_bound μ δ h D hDm hDL2 ε' hε'.le N₀ hN₀ q t T hT n
    (by have := le_of_max_le_right hn; omega)
  have d1 := charFun_map_sub_le μ _ _ (hVm n) hUm hint θ
  have d2 := hN1 n (le_of_max_le_left hn)
  have d3 : dist (g s) (g (canonVar μ)) < ε / 3 := hgη s (by
    rw [Real.dist_eq]; exact lt_of_le_of_lt hsσ (by simpa [abs_of_pos hε'] using he3))
  rw [← dist_eq_norm] at d1
  have d1' : dist (charFun (μ.map fun x => WithLp.toLp 2 (fun i : Fin q => canonX n (t i) x)) θ)
      (charFun (μ.map fun x => WithLp.toLp 2 (fun i : Fin q =>
      (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
        ∑ k ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) * (t i : ℝ)⌋₊, D k x)) θ) < ε / 3 :=
    d1.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbd (norm_nonneg _)) he2)
  calc _ ≤ _ := dist_triangle4 _ _ (g s) _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add d1' d2) d3
    _ = ε := by ring
