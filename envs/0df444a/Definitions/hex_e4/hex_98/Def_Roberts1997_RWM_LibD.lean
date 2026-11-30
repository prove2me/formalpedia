-- Prove2me | Definitions.hex_e4.hex_98.Def_Roberts1997_RWM_LibD
-- name    : Roberts1997_RWM_LibD
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:03:53.532535+00:00
-- url     : https://prove2.me/theorems/e498a291-97b0-5a4e-aebc-e0b2c785d90e
-- title:
--   Library: well-posedness of the Langevin martingale problem
-- statement:
--   Proved well-posedness of the Langevin martingale problem of Roberts–Gelman–Gilks (1997), equation (1.2): for every initial probability law $\nu$ on $\mathbb R$ there is exactly one law $Q$ on continuous paths under which the coordinate process solves the martingale problem for
--
--   $$GV(x)=h(l)\Bigl[\tfrac12V''(x)+\tfrac12(\log f)'(x)V'(x)\Bigr],\qquad V\in C_c^\infty,$$
--
--   with initial law $\nu$ (encoding `EthierKurtz.IsContinuousDiffusionLaw`). The diffusion coefficient $h(l)>0$ is constant and the drift is Lipschitz since $f'/f$ is. Existence and uniqueness are derived from the proved platform theorems on time-inhomogeneous diffusions (local well-posedness, one-dimensional marginal uniqueness, finite-dimensional uniqueness), and a finite measure on continuous paths is determined by its finite-dimensional distributions. Also: continuity of the coefficients.
--
--   **Formalization Note** Helpers are in `Roberts1997.RWM.D`.
-- source:
--   Roberts, Gelman, Gilks (1997), Ann. Appl. Probab. 7(1) 110-120, https://doi.org/10.1214/aoap/1034625254, Section 2 (proof of Theorem 1.1); Ethier-Kurtz (1986) Ch. 7 Thm 4.1

import Definitions.hex_9c.hex_ca.Def_Roberts1997_RWM_Characteristics
import Theorems.hex_88.hex_98.Thm_EthierKurtz_time_inhomogeneous_diffusion_one_dim_unique
import Theorems.hex_44.hex_98.Thm_EthierKurtz_tid_fdd_unique_of_shifted_one_dim_unique
import Theorems.hex_df.hex_32.Thm_EthierKurtz_tid_exists_of_local_wellposed
import Theorems.hex_d4.hex_78.Thm_EthierKurtz_isContinuousDiffusionLaw_of_bcf_tests
import Theorems.hex_3c.hex_c9.Thm_EthierKurtz_ex_smooth_exists


open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM.D

variable {f : ℝ → ℝ}

theorem D_Phi_pos (y : ℝ) : 0 < Phi y := by
  unfold Phi
  rw [cdf_eq_real]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h0
  have h1 := gaussianReal_absolutelyContinuous' (0 : ℝ) (v := 1) one_ne_zero h0
  rw [Real.volume_Iic] at h1
  exact ENNReal.top_ne_zero h1

theorem D_speed_pos (l : ℝ) (hl : 0 < l) : 0 < speed f l := by
  unfold speed speedI
  have := D_Phi_pos (-(l * Real.sqrt (fisherI f)) / 2)
  positivity

theorem D_norm_toE1 (r : ℝ) : ‖toE1 r‖ = |r| := by
  unfold toE1
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

theorem D_norm_E1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

theorem D_continuous_toE1 : Continuous toE1 := by
  unfold toE1
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)

theorem D_logD_lip (hf : IsRegularTarget f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y z, |deriv f y / f y - deriv f z / f z| ≤ K * |y - z| := by
  obtain ⟨K, hK⟩ := hf.lipschitz_logDeriv
  refine ⟨K, K.2, fun y z => ?_⟩
  have := hK.dist_le_mul y z
  simpa [Real.dist_eq] using this

theorem D_bE_growth (hf : IsRegularTarget f) (l : ℝ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x, ‖bE f l x‖ ≤ A + B * ‖x‖ := by
  obtain ⟨K, hK0, hK⟩ := D_logD_lip hf
  refine ⟨|speed f l / 2| * |deriv f 0 / f 0|, |speed f l / 2| * K, by positivity,
    by positivity, fun x => ?_⟩
  unfold bE
  rw [D_norm_toE1, D_norm_E1, abs_mul]
  have h1 : |deriv f (x 0) / f (x 0)| ≤ |deriv f 0 / f 0| + K * |x 0| := by
    have := hK (x 0) 0
    rw [sub_zero] at this
    have := abs_sub_abs_le_abs_sub (deriv f (x 0) / f (x 0)) (deriv f 0 / f 0)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (speed f l / 2))
  nlinarith [abs_nonneg (speed f l / 2)]

theorem D_logD_continuous (hf : IsRegularTarget f) : Continuous (fun y => deriv f y / f y) := by
  obtain ⟨K, hK⟩ := hf.lipschitz_logDeriv
  exact hK.continuous

end Roberts1997.RWM.D


open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM.D

noncomputable def D_aC (c : ℝ) :
    ℝ≥0 × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  fun _ => c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))

def D_bC (b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :
    ℝ≥0 × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun z => b z.2

theorem D_aC_meas (c : ℝ) : Measurable (D_aC c) := measurable_const

theorem D_bC_meas {b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hb : Continuous b) : Measurable (D_bC b) := hb.measurable.comp measurable_snd

theorem D_aC_sym (c : ℝ) : ∀ z u v,
    inner ℝ (D_aC c z u) v = inner ℝ u (D_aC c z v) := by
  intro z u v
  simp [D_aC, real_inner_smul_left, real_inner_smul_right]

theorem D_aC_inner (c : ℝ) (z) (u : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ u (D_aC c z u) = c * ‖u‖ ^ 2 := by
  simp [D_aC, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem D_aC_nonneg {c : ℝ} (hc : 0 ≤ c) : ∀ z u, 0 ≤ inner ℝ u (D_aC c z u) := by
  intro z u; rw [D_aC_inner]; positivity

theorem D_aC_norm {c : ℝ} (hc : 0 ≤ c) (z) : ‖D_aC c z‖ ≤ c := by
  unfold D_aC
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  calc c * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ ≤ c * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hc
    _ = c := mul_one c

theorem D_hlocal {c : ℝ} (hc : 0 ≤ c) {b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hb : Continuous b) :
    ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin 1)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖D_aC c z‖ ≤ M ∧ ‖D_bC b z‖ ≤ M := by
  intro C hC
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (hb.comp continuous_snd).continuousOn
  exact ⟨max c B, fun z hz => ⟨(D_aC_norm hc z).trans (le_max_left _ _),
    (hB z hz).trans (le_max_right _ _)⟩⟩

theorem D_hell {c : ℝ} (hc : 0 < c) :
    ∀ (x : EuclideanSpace ℝ (Fin 1)) (T : ℝ≥0), 0 < T →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ≥0, t ≤ T →
        ∀ θ : EuclideanSpace ℝ (Fin 1), ‖θ‖ = 1 →
          ε ≤ inner ℝ θ (D_aC c (t, x) θ) := by
  intro x T _
  exact ⟨c, hc, fun t _ θ hθ => by rw [D_aC_inner, hθ]; simp⟩

theorem D_hspatial (c : ℝ) :
    ∀ (x : EuclideanSpace ℝ (Fin 1)) (T : ℝ≥0), 0 < T →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y : EuclideanSpace ℝ (Fin 1), ‖y - x‖ < δ →
          ∀ t : ℝ≥0, t ≤ T → ‖D_aC c (t, y) - D_aC c (t, x)‖ < ε := by
  intro x T _ ε hε
  exact ⟨1, one_pos, fun y _ t _ => by simp [D_aC, hε]⟩

theorem D_hgrowth {c : ℝ} (hc : 0 ≤ c) {b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : ∀ x, ‖b x‖ ≤ A + B * ‖x‖) :
    ∃ K : ℝ, ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)),
      ‖D_aC c (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧
      inner ℝ x (D_bC b (t, x)) ≤ K * (1 + ‖x‖ ^ 2) := by
  refine ⟨c + A + B, fun t x => ⟨?_, ?_⟩⟩
  · have h1 := D_aC_norm hc (t, x)
    have : 0 ≤ ‖x‖ ^ 2 := by positivity
    nlinarith
  · have h1 : inner ℝ x (D_bC b (t, x)) ≤ ‖x‖ * ‖b x‖ := by
      have := real_inner_le_norm x (b x)
      simpa [D_bC] using this
    have h2 := hg x
    have hx : 0 ≤ ‖x‖ := norm_nonneg x
    have h3 : ‖x‖ * ‖b x‖ ≤ ‖x‖ * (A + B * ‖x‖) := mul_le_mul_of_nonneg_left h2 hx
    nlinarith [sq_nonneg (‖x‖ - 1)]

theorem D_uniq {c : ℝ} (hc : 0 < c) {b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hb : Continuous b) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : ∀ x, ‖b x‖ ≤ A + B * ‖x‖)
    (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ] :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ P : Measure Ω, IsProbabilityMeasure P →
        ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1),
          EthierKurtz.SolvesTimeInhomogeneousDiffusion (D_aC c) (D_bC b) μ P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 1),
                EthierKurtz.SolvesTimeInhomogeneousDiffusion (D_aC c) (D_bC b) μ Q Y →
                ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q :=
  EthierKurtz.time_inhomogeneous_diffusion_one_dim_unique 1 (D_aC c) (D_bC b)
    (D_aC_meas c) (D_bC_meas hb) (D_aC_sym c) (D_aC_nonneg hc.le) (D_hlocal hc.le hb)
    (D_hell hc) (D_hspatial c) (D_hgrowth hc.le hA hB hg) μ

theorem D_op_eq (c : ℝ) (b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (u : ℝ≥0)
    (g : EuclideanSpace ℝ (Fin 1) → ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    EthierKurtz.diffusionOperator (fun x => D_aC c (u, x)) (fun x => D_bC b (u, x)) g y =
      EthierKurtz.diffusionMatrixOperator (fun _ => Matrix.of fun _ _ => c) b g y := by
  unfold EthierKurtz.diffusionOperator EthierKurtz.diffusionMatrixOperator
  simp [D_aC, D_bC, Fin.sum_univ_one]

end Roberts1997.RWM.D


open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM.D

theorem D_eval_meas :
    Measurable (fun p : ℝ≥0 × {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} =>
      p.2.val p.1) :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x}) => x.val t)
    (fun x => x.2) (fun t => (measurable_pi_apply t).comp measurable_subtype_coe)

theorem D_ext_of_fdd
    (Q1 Q2 : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x})
    [IsFiniteMeasure Q1] [IsFiniteMeasure Q2]
    (h : ∀ (n : ℕ) (t : Fin n → ℝ≥0),
      Measure.map (fun w i => w.val (t i)) Q1 = Measure.map (fun w i => w.val (t i)) Q2) :
    Q1 = Q2 := by
  have hv : Measure.map Subtype.val Q1 = Measure.map Subtype.val Q2 := by
    have hP : IsProjectiveLimit (Measure.map Subtype.val Q1)
        (fun J => (Measure.map Subtype.val Q1).map J.restrict) := fun _ => rfl
    have : ∀ J : Finset ℝ≥0, IsFiniteMeasure
        ((Measure.map Subtype.val Q1).map (Finset.restrict (π := fun _ => EuclideanSpace ℝ (Fin 1)) J)) :=
      fun J => inferInstance
    refine IsProjectiveLimit.unique hP ?_
    intro J
    let e : Fin J.card ≃ J := J.equivFin.symm
    let φ : (Fin J.card → EuclideanSpace ℝ (Fin 1)) → (J → EuclideanSpace ℝ (Fin 1)) :=
      fun g b => g (e.symm b)
    have hφ : Measurable φ := measurable_pi_lambda _ fun b => measurable_pi_apply _
    have hcomp : (fun w : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} =>
        J.restrict w.val) = φ ∘ (fun w i => w.val (e i)) := by
      funext w b
      simp [φ, Finset.restrict]
    have hm : Measurable (fun w : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} =>
        fun i => w.val (e i)) :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp measurable_subtype_coe
    have hres : Measurable (Finset.restrict (π := fun _ : ℝ≥0 => EuclideanSpace ℝ (Fin 1)) J) :=
      Finset.measurable_restrict J
    show Measure.map J.restrict (Measure.map Subtype.val Q2) =
      Measure.map J.restrict (Measure.map Subtype.val Q1)
    rw [Measure.map_map hres measurable_subtype_coe, Measure.map_map hres measurable_subtype_coe]
    change Measure.map (fun w => J.restrict w.val) Q2 = Measure.map (fun w => J.restrict w.val) Q1
    rw [hcomp, ← Measure.map_map hφ hm, ← Measure.map_map hφ hm]
    exact congrArg (Measure.map φ) (h J.card (fun i => (e i : ℝ≥0))).symm
  ext S hS
  obtain ⟨A, hA, rfl⟩ := hS
  rw [← Measure.map_apply measurable_subtype_coe hA, ← Measure.map_apply measurable_subtype_coe hA,
    hv]

end Roberts1997.RWM.D


open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM.D

variable {f : ℝ → ℝ}

theorem D_bE_cont (hf : IsRegularTarget f) (l : ℝ) : Continuous (bE f l) := by
  unfold bE
  exact D_continuous_toE1.comp (continuous_const.mul
    ((D_logD_continuous hf).comp (PiLp.continuous_apply 2 _ 0)))

theorem D_aE_cont (f : ℝ → ℝ) (l : ℝ) : Continuous (aE f l) := continuous_const

open scoped ContDiff in
theorem D_gen_meas (hf : IsRegularTarget f) (l : ℝ) (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hg : ContDiff ℝ ∞ g) :
    Measurable (EthierKurtz.diffusionMatrixOperator (aE f l) (bE f l) g) := by
  have h1 : Continuous (fun x => fderiv ℝ g x (bE f l x)) :=
    (hg.continuous_fderiv (by simp)).clm_apply (D_bE_cont hf l)
  unfold EthierKurtz.diffusionMatrixOperator
  refine Measurable.add (Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => Measurable.mul measurable_const
      (measurable_fderiv_apply_const ℝ _ _)) _) h1.measurable

open scoped ContDiff in
theorem D_pathF_meas (g : EuclideanSpace ℝ (Fin 1) → ℝ) (hgc : Continuous g)
    (G : EuclideanSpace ℝ (Fin 1) → ℝ) (hG : Measurable G) (s t : ℝ≥0) (k : ℕ)
    (q : Fin k → ℝ≥0) (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin 1)) ℝ) :
    Measurable (fun x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} =>
      (g (x.val t) - g (x.val s) - ∫ u in (s : ℝ)..(t : ℝ), G (x.val u.toNNReal)) *
        ∏ i, h i (x.val (q i))) := by
  have hev : ∀ τ : ℝ≥0, Measurable
      (fun x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} => x.val τ) :=
    fun τ => (measurable_pi_apply τ).comp measurable_subtype_coe
  have hF : Measurable (fun p : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} × ℝ =>
      G (p.1.val p.2.toNNReal)) :=
    hG.comp (D_eval_meas.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
      measurable_fst))
  have hI : ∀ a b : ℝ, Measurable
      (fun x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} =>
        ∫ u in Set.Ioc a b, G (x.val u.toNNReal)) := fun a b =>
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc a b))).measurable
  have hint : Measurable (fun x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} =>
      ∫ u in (s : ℝ)..(t : ℝ), G (x.val u.toNNReal)) := by
    simp only [intervalIntegral]
    exact (hI _ _).sub (hI _ _)
  refine Measurable.mul (((hgc.measurable.comp (hev t)).sub (hgc.measurable.comp (hev s))).sub
    hint) (Finset.measurable_prod _ fun i _ => (h i).continuous.measurable.comp (hev (q i)))

theorem D_sol_of_cdl (f : ℝ → ℝ) (l : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 1)))
    (Q : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x})
    (hQ : EthierKurtz.IsContinuousDiffusionLaw (aE f l) (bE f l) ν Q
      (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x}) => x.val t)) :
    EthierKurtz.SolvesTimeInhomogeneousDiffusion (D_aC (speed f l)) (D_bC (bE f l)) ν Q
      (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x}) => x.val t) := by
  refine ⟨D_eval_meas, hQ.2.2.1, fun g hg hgc s t hst k q hq h => ?_⟩
  have := hQ.2.2.2 g hg hgc s t hst k q hq (fun i => ⇑(h i)) (fun i =>
    ⟨(h i).continuous.measurable, ‖h i‖, fun x => by
      simpa [Real.norm_eq_abs] using (h i).norm_coe_le_norm x⟩)
  simp only [D_op_eq]
  exact this

end Roberts1997.RWM.D


open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM.D

variable {f : ℝ → ℝ}

def D_clamp (c r : ℝ) : ℝ := max (c - 1) (min (c + 1) r)

theorem D_clamp_cont (c : ℝ) : Continuous (D_clamp c) := by
  unfold D_clamp; fun_prop

theorem D_clamp_mem (c r : ℝ) : D_clamp c r ∈ Set.Icc (c - 1) (c + 1) := by
  unfold D_clamp
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem D_clamp_eq {c r : ℝ} (h : |r - c| < 1) : D_clamp c r = r := by
  unfold D_clamp
  rw [abs_lt] at h
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

noncomputable def D_btr (f : ℝ → ℝ) (l : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun y => bE f l (toE1 (D_clamp (x₀ 0) (y 0)))

theorem D_btr_cont (hf : IsRegularTarget f) (l : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    Continuous (D_btr f l x₀) :=
  (D_bE_cont hf l).comp (D_continuous_toE1.comp ((D_clamp_cont _).comp
    (PiLp.continuous_apply 2 _ 0)))

theorem D_btr_bdd (hf : IsRegularTarget f) (l : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖D_btr f l x₀ y‖ ≤ M := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := x₀ 0 - 1) (b := x₀ 0 + 1)).exists_bound_of_continuousOn
    ((D_bE_cont hf l).comp D_continuous_toE1).continuousOn
  exact ⟨max B 0, le_max_right _ _, fun y =>
    (hB _ (D_clamp_mem _ _)).trans (le_max_left _ _)⟩

theorem D_btr_eq (l : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 1)) (h : ‖x - x₀‖ < 1) :
    D_btr f l x₀ x = bE f l x := by
  have h1 : |x 0 - x₀ 0| < 1 := by
    rw [D_norm_E1] at h; simpa using h
  unfold D_btr
  rw [D_clamp_eq h1]
  rfl

theorem D_exists (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l)
    (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1),
          (∀ w, Continuous (fun t => X t w)) ∧
          EthierKurtz.SolvesTimeInhomogeneousDiffusion (D_aC (speed f l)) (D_bC (bE f l))
            μ P X := by
  have hc := D_speed_pos (f := f) l hl
  obtain ⟨A, B, hA, hB, hg⟩ := D_bE_growth hf l
  have hb := D_bE_cont hf l
  refine EthierKurtz.tid_exists_of_local_wellposed 1 (D_aC (speed f l)) (D_bC (bE f l))
    (D_aC_meas _) (D_bC_meas hb) (D_aC_nonneg hc.le) (D_hlocal hc.le hb)
    (D_hgrowth hc.le hA hB hg) ?_ μ
  intro x₀ T
  obtain ⟨Mb, hMb0, hMb⟩ := D_btr_bdd hf l x₀
  have hb' := D_btr_cont hf l x₀
  refine ⟨1, one_pos, D_aC (speed f l), D_bC (D_btr f l x₀), D_aC_meas _, D_bC_meas hb',
    D_aC_nonneg hc.le, ⟨max (speed f l) Mb, fun z => ⟨(D_aC_norm hc.le z).trans
      (le_max_left _ _), (hMb z.2).trans (le_max_right _ _)⟩⟩,
    fun t x _ hx => ⟨rfl, D_btr_eq l x₀ x hx⟩, ?_, ?_⟩
  · intro s ν hν
    obtain ⟨K, _, hK⟩ := EthierKurtz.ex_smooth_exists 1 (speed f l) (max (speed f l) Mb) hc
      (hc.le.trans (le_max_left _ _))
    exact hK (D_aC (speed f l)) (D_bC (D_btr f l x₀)) (LocallyLipschitz.const _)
      (hb'.comp continuous_snd) (D_aC_sym _) (fun z θ => by rw [D_aC_inner])
      (fun z => ⟨(D_aC_norm hc.le z).trans (le_max_left _ _),
        (hMb z.2).trans (le_max_right _ _)⟩) ν hν |>.imp fun Ω h => h.imp fun m h =>
          h.imp fun P h => ⟨h.1, h.2.imp fun X h => ⟨h.1, h.2.1⟩⟩
  · intro s ν hν Ω m P hP X _ hX Ω' m' Q hQ Y _ hY
    haveI := hν
    exact D_uniq hc hb' hMb0 le_rfl (fun x => by simpa using hMb x) ν Ω m P hP X hX
      Ω' m' Q hQ Y hY

end Roberts1997.RWM.D



open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM

variable {f : ℝ → ℝ}

theorem langevin_wellposed (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) :
    ∀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)),
      ∃! Q : ProbabilityMeasure {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x},
        EthierKurtz.IsContinuousDiffusionLaw (aE f l) (bE f l) ν
          (Q : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x})
          (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x}) => x.val t) := by
  intro ν
  have hc := D.D_speed_pos (f := f) l hl
  obtain ⟨A, B, hA, hB, hg⟩ := D.D_bE_growth hf l
  have hb := D.D_bE_cont hf l

  obtain ⟨Ω, m, P, hP, X, hXc, hS⟩ := D.D_exists hf l hl (ν : Measure (EuclideanSpace ℝ (Fin 1)))
  let _ : MeasurableSpace Ω := m
  have hXm : ∀ t, Measurable (X t) := fun t =>
    hS.1.comp (measurable_const.prodMk measurable_id)
  let Φ : Ω → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} :=
    fun w => ⟨fun t => X t w, hXc w⟩
  have hΦ : Measurable Φ := (measurable_pi_lambda _ fun t => hXm t).subtype_mk
  have hQprob : IsProbabilityMeasure (Measure.map Φ P) :=
    Measure.isProbabilityMeasure_map hΦ.aemeasurable
  have hcdl : EthierKurtz.IsContinuousDiffusionLaw (aE f l) (bE f l) ν (Measure.map Φ P)
      (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x}) => x.val t) := by
    refine EthierKurtz.isContinuousDiffusionLaw_of_bcf_tests (aE f l) (bE f l)
      (D.D_aE_cont f l) hb ν (Measure.map Φ P) _
      (fun t => (measurable_pi_apply t).comp measurable_subtype_coe) (fun w => w.2) ?_ ?_
    · rw [Measure.map_map (g := fun x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} =>
        x.val 0) ((measurable_pi_apply 0).comp measurable_subtype_coe) hΦ]
      exact hS.2.1
    · intro g hg hgc s t hst k q hq h
      rw [integral_map hΦ.aemeasurable (D.D_pathF_meas g hg.continuous _
        (D.D_gen_meas hf l g hg) s t k q h).aestronglyMeasurable]
      have := hS.2.2 g hg hgc s t hst k q hq h
      simp only [D.D_op_eq] at this
      exact this
  refine ⟨⟨Measure.map Φ P, hQprob⟩, hcdl, ?_⟩

  intro Q' hQ'
  have hS' := D.D_sol_of_cdl f l _ _ hQ'
  have hS0 := D.D_sol_of_cdl f l _ _ hcdl
  have h1 : ∀ (r : ℝ≥0) (ν' : Measure (EuclideanSpace ℝ (Fin 1))), IsProbabilityMeasure ν' →
      ∀ (Ω : Type) (m : MeasurableSpace Ω),
        let _ : MeasurableSpace Ω := m
        ∀ P : Measure Ω, IsProbabilityMeasure P →
          ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1),
            EthierKurtz.SolvesTimeInhomogeneousDiffusion
              (fun z => D.D_aC (speed f l) (r + z.1, z.2))
              (fun z => D.D_bC (bE f l) (r + z.1, z.2)) ν' P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 1),
                EthierKurtz.SolvesTimeInhomogeneousDiffusion
                  (fun z => D.D_aC (speed f l) (r + z.1, z.2))
                  (fun z => D.D_bC (bE f l) (r + z.1, z.2)) ν' Q Y →
                ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q := by
    intro r ν' hν'
    have := hν'
    exact D.D_uniq hc hb hA hB hg ν'
  have hfdd := EthierKurtz.tid_fdd_unique_of_shifted_one_dim_unique 1 (D.D_aC (speed f l))
    (D.D_bC (bE f l)) h1 (ν : Measure (EuclideanSpace ℝ (Fin 1)))
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} inferInstance Q' inferInstance _ hS'
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} inferInstance (Measure.map Φ P)
    hQprob _ hS0
  exact Subtype.ext (D.D_ext_of_fdd (Q' : Measure _) (Measure.map Φ P) hfdd)

theorem aE_continuous (f : ℝ → ℝ) (l : ℝ) : Continuous (aE f l) := continuous_const

theorem bE_continuous (hf : IsRegularTarget f) (l : ℝ) : Continuous (bE f l) :=
  D.D_bE_cont hf l

theorem aE_posSemidef (hf : IsRegularTarget f) (l : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (aE f l x).PosSemidef := by
  have h0 : 0 ≤ speed f l := by
    unfold speed speedI Phi
    have := cdf_nonneg (gaussianReal 0 1) (-(l * Real.sqrt (fisherI f)) / 2)
    positivity
  have : aE f l x = Matrix.diagonal (fun _ => speed f l) := by
    ext i j
    fin_cases i; fin_cases j
    simp [aE]
  rw [this]
  exact Matrix.PosSemidef.diagonal (fun _ => h0)

end Roberts1997.RWM


