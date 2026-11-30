-- Prove2me | solution 1 for SampQueryLB.LSISampling.lemma_8_6
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T08:15:54.807207+00:00
-- url     : https://prove2.me/submissions/d3b80bc8-bc24-4068-b093-9505973903c0

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
import Theorems.hex_09.hex_3c.Thm_SampQueryLB_LSISampling_lemma_8_2
import Theorems.hex_d9.hex_2a.Thm_SampQueryLB_LSISampling_lemma_8_5

/-!
# Lemma 8.6 — uniform normalizers and a common warm start

Zhou, Suzuki, *Towards the Query Complexity of Sampling under Strong Log-Concavity and
Log-Sobolev Inequalities*, arXiv:2611.05813, §8.2, Lemma 8.6.

Write `h = h_t` for the capped hinge, `q_d` for the density of the latitude `s_u` under `γ_0`,
`φ` for the standard Gaussian density, `Z_β = ∫ e^{β h} q_d`, `b_u(x) = χ(‖x‖/√d) h(s_u(x))`,
`Z_u = ∫ e^{b_u} dγ_0` and `π_u = (e^{b_u}/Z_u) γ_0`.

* **Angular normalizers.** With `m = 2βt` and `δ = 2β(1-β)t²`, completing the square gives
  `e^{2βt(|s|-t)₊} φ(s) ≤ φ(s) + e^{-δ} φ(s-m) + e^{-δ} φ(s+m)`. Together with
  `h ≤ 2t(|s|-t)₊ + 2η` (Lemma 8.2) and `q_d ≤ e^{5/d} φ` (Lemma 8.5) this yields
  `Z_β ≤ e^{2η+5/d} (1 + 2e^{-δ}) ≤ 3.1`. The lower bound is `e^{βh} ≥ 1` and `∫ q_d = 1`.
* **The normalizer `Z_u`.** Since `0 ≤ χ ≤ 1` and `h ≥ 0`, `b_u ≤ h ∘ s_u`, so
  `Z_u ≤ ∫ e^{h(s_u)} dγ_0 = Z_1 ≤ 3.1` by the law of the latitude (Lemma 8.5).
* **Warm start.** `γ_0 = (Z_u e^{-b_u}) π_u` and `Z_u e^{-b_u} ≤ Z_u ≤ 3.1`.

The constant is `D = max(D₅, 1)`, where `D₅` is the constant of Lemma 8.5.
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.LSISampling.Normalizers

open SampQueryLB.LSISampling

/-! ## The standard Gaussian density -/

theorem phi_nonneg (s : ℝ) : 0 ≤ phi s :=
  div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem phi_eq : phi = fun s : ℝ => Real.exp (-(1 / 2) * s ^ 2) / Real.sqrt (2 * Real.pi) := by
  funext s
  unfold phi
  congr 2
  ring

theorem integrable_phi : Integrable phi := by
  rw [phi_eq]
  exact (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).div_const _

theorem integral_phi : ∫ s, phi s = 1 := by
  have h2 : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [phi_eq, integral_div, integral_gaussian, show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  exact div_self h2.ne'

/-- Completing the square: the Gaussian density tilted by the uncapped hinge is dominated by the
sum of the density and its two translates by `±2βt`. -/
theorem tilt_le (t β s : ℝ) :
    Real.exp (β * (2 * t * max (|s| - t) 0)) * phi s ≤
      phi s + Real.exp (-(2 * β * (1 - β) * t ^ 2)) * phi (s - 2 * β * t) +
        Real.exp (-(2 * β * (1 - β) * t ^ 2)) * phi (s + 2 * β * t) := by
  have he : 0 < Real.exp (-(2 * β * (1 - β) * t ^ 2)) := Real.exp_pos _
  have key1 : Real.exp (β * (2 * t * (s - t))) * phi s =
      Real.exp (-(2 * β * (1 - β) * t ^ 2)) * phi (s - 2 * β * t) := by
    unfold phi
    rw [← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have key2 : Real.exp (β * (2 * t * (-s - t))) * phi s =
      Real.exp (-(2 * β * (1 - β) * t ^ 2)) * phi (s + 2 * β * t) := by
    unfold phi
    rw [← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hm := mul_nonneg he.le (phi_nonneg (s - 2 * β * t))
  have hp := mul_nonneg he.le (phi_nonneg (s + 2 * β * t))
  rcases le_or_gt (|s|) t with h | h
  · rw [max_eq_right (by linarith), mul_zero, mul_zero, Real.exp_zero, one_mul]
    linarith
  · rw [max_eq_left (by linarith)]
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs, key1]
      linarith [phi_nonneg s]
    · rw [abs_of_neg hs, key2]
      linarith [phi_nonneg s]

theorem integrable_dom (c m e : ℝ) :
    Integrable (fun s => c * (phi s + e * phi (s - m) + e * phi (s + m))) := by
  have h1 : Integrable (fun s => e * phi (s - m)) := (integrable_phi.comp_sub_right m).const_mul e
  have h2 : Integrable (fun s => e * phi (s + m)) := (integrable_phi.comp_add_right m).const_mul e
  exact ((integrable_phi.add h1).add h2).const_mul c

theorem integral_dom (c m e : ℝ) :
    ∫ s, c * (phi s + e * phi (s - m) + e * phi (s + m)) = c * (1 + e + e) := by
  have h1 : Integrable (fun s => e * phi (s - m)) := (integrable_phi.comp_sub_right m).const_mul e
  have h2 : Integrable (fun s => e * phi (s + m)) := (integrable_phi.comp_add_right m).const_mul e
  have h0 : Integrable (fun s => phi s + e * phi (s - m)) := integrable_phi.add h1
  rw [integral_const_mul, integral_add h0 h2, integral_add integrable_phi h1,
    integral_const_mul, integral_const_mul, integral_sub_right_eq_self phi m,
    integral_add_right_eq_self phi m, integral_phi, mul_one]

/-! ## The capped hinge against the uncapped one -/

theorem beta_hinge_le {ϱ : ℝ → ℝ} {t β : ℝ} (ht : 0 ≤ t) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {s : ℝ}
    (h : |hinge ϱ t s - sharpHinge t s| ≤ 2 * eta) :
    β * hinge ϱ t s ≤ β * (2 * t * max (|s| - t) 0) + 2 * eta := by
  have h1 : hinge ϱ t s ≤ sharpHinge t s + 2 * eta := by linarith [(abs_le.mp h).2]
  have h2 : sharpHinge t s ≤ 2 * t * max (|s| - t) 0 := by
    unfold sharpHinge
    have h3 : 0 ≤ max (|s| - 3 * t) 0 := le_max_right _ _
    nlinarith [mul_nonneg ht h3]
  have heta : (0 : ℝ) < eta := by unfold eta; norm_num
  calc β * hinge ϱ t s ≤ β * (2 * t * max (|s| - t) 0 + 2 * eta) :=
        mul_le_mul_of_nonneg_left (by linarith) hβ0
    _ = β * (2 * t * max (|s| - t) 0) + β * (2 * eta) := by ring
    _ ≤ β * (2 * t * max (|s| - t) 0) + 2 * eta := by nlinarith

theorem exp_le_of_le {x : ℝ} (hx : x ≤ 1 / 31) : Real.exp x ≤ 31 / 30 := by
  have h1 : Real.exp x ≤ Real.exp (1 / 31) := Real.exp_le_exp.mpr hx
  have h2 : (30 : ℝ) / 31 ≤ Real.exp (-(1 / 31)) := by
    have := Real.add_one_le_exp (-(1 / 31 : ℝ))
    linarith
  have h3 : Real.exp (1 / 31) * Real.exp (-(1 / 31)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : 0 < Real.exp (1 / 31 : ℝ) := Real.exp_pos _
  nlinarith

/-! ## The latitude and its density -/

theorem lat_eq (d : ℕ) (u x : Point d) : lat d u x = Real.sqrt d * (⟪u, x⟫ / ‖x‖) := by
  unfold lat
  split_ifs with h
  · simp [h]
  · rw [mul_div_assoc]

theorem measurable_lat (d : ℕ) (u : Point d) : Measurable (lat d u) := by
  have h : lat d u = fun x => Real.sqrt d * (⟪u, x⟫ / ‖x‖) := funext (lat_eq d u)
  rw [h]
  exact measurable_const.mul ((measurable_const.inner measurable_id).div measurable_norm)

theorem measurable_latDensity (d : ℕ) : Measurable (latDensity d) := by
  unfold latDensity
  exact Measurable.ite (measurableSet_lt measurable_abs measurable_const)
    (measurable_const.mul ((measurable_const.sub
      ((measurable_id.pow_const 2).div_const _)).pow_const _)) measurable_const

theorem latDensity_nonneg {d : ℕ} (hd : 2 ≤ d) (s : ℝ) : 0 ≤ latDensity d s := by
  unfold latDensity
  split_ifs with h
  · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : s ^ 2 < (d : ℝ) := by
      have := (Real.lt_sqrt (abs_nonneg s)).mp h
      rwa [sq_abs] at this
    have h4 : 0 ≤ 1 - s ^ 2 / (d : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      exact h3.le
    exact mul_nonneg (div_nonneg h1.le (mul_nonneg (Real.sqrt_nonneg _) h2.le))
      (Real.rpow_nonneg h4 _)
  · exact le_refl 0

/-! ## The base measure `γ_0` -/

theorem integral_exp_neg_baseB_pos (d : ℕ) : 0 < ∫ x : Point d, Real.exp (-baseB d x) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Point d) (b := 3 / 4)
    (by norm_num)
  have heq : (fun x : Point d => Real.exp (-baseB d x)) =
      fun v : Point d => Real.exp (-(3 / 4 : ℝ) * ‖v‖ ^ 2) := by
    funext x
    unfold baseB
    rw [neg_mul]
  rw [heq, h]
  positivity

theorem integrable_exp_neg_baseB (d : ℕ) :
    Integrable (fun x : Point d => Real.exp (-baseB d x)) :=
  Integrable.of_integral_ne_zero (integral_exp_neg_baseB_pos d).ne'

theorem partition_baseB (d : ℕ) :
    partition (baseB d) = ENNReal.ofReal (∫ x : Point d, Real.exp (-baseB d x)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_baseB d)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  rfl

theorem gamma0_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (gamma0 d) := by
  have h0 : partition (baseB d) ≠ 0 := by
    rw [partition_baseB]
    exact (ENNReal.ofReal_pos.mpr (integral_exp_neg_baseB_pos d)).ne'
  have htop : partition (baseB d) ≠ ⊤ := by
    rw [partition_baseB]
    exact ENNReal.ofReal_ne_top
  constructor
  unfold gamma0 gibbs
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

/-- Integration against the law of the latitude. -/
theorem integral_comp_lat {d : ℕ} {u : Point d}
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    (hqn : ∀ s, 0 ≤ latDensity d s) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f (lat d u x) ∂gamma0 d = ∫ s, f s * latDensity d s := by
  calc ∫ x, f (lat d u x) ∂gamma0 d = ∫ s, f s ∂((gamma0 d).map (lat d u)) :=
        (integral_map (measurable_lat d u).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ s, f s ∂(volume.withDensity (fun s => ENNReal.ofReal (latDensity d s))) := by
        rw [hmap]
    _ = ∫ s, (ENNReal.ofReal (latDensity d s)).toReal • f s :=
        integral_withDensity_eq_integral_toReal_smul (measurable_latDensity d).ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f
    _ = ∫ s, f s * latDensity d s := by
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        show (ENNReal.ofReal (latDensity d s)).toReal • f s = f s * latDensity d s
        rw [ENNReal.toReal_ofReal (hqn s), smul_eq_mul, mul_comm]

theorem integral_latDensity {d : ℕ} {u : Point d}
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    (hqn : ∀ s, 0 ≤ latDensity d s) : ∫ s, latDensity d s = 1 := by
  have := gamma0_isProbabilityMeasure d
  have h := integral_comp_lat hmap hqn (f := fun _ => (1 : ℝ)) measurable_const
  rw [integral_const, probReal_univ, one_smul] at h
  simpa using h.symm

/-! ## The angular normalizers `Z_β` -/

theorem angZ_bounds {ϱ : ℝ → ℝ} {t : ℝ} (ht : 4 ≤ t) {d : ℕ} (hd : 256 ≤ d)
    (hcont : Continuous (hinge ϱ t)) (hh0 : ∀ s, 0 ≤ hinge ϱ t s)
    (hsharp : ∀ s, |hinge ϱ t s - sharpHinge t s| ≤ 2 * eta)
    (hq : ∀ s, latDensity d s ≤ Real.exp (5 / d) * phi s)
    (hq1 : ∫ s, latDensity d s = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    1 ≤ angZ ϱ d t β ∧ angZ ϱ d t β ≤ 3.1 := by
  have hqn : ∀ s, 0 ≤ latDensity d s := latDensity_nonneg (by omega)
  have hd' : (256 : ℝ) ≤ d := by exact_mod_cast hd
  set c : ℝ := Real.exp (2 * eta + 5 / d) with hc
  set e : ℝ := Real.exp (-(2 * β * (1 - β) * t ^ 2)) with he
  have hc0 : 0 < c := Real.exp_pos _
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [he, Real.exp_le_one_iff, neg_nonpos]
    have : 0 ≤ 1 - β := by linarith
    positivity
  have hc1 : c ≤ 31 / 30 := by
    refine exp_le_of_le ?_
    have h5 : (5 : ℝ) / d ≤ 5 / 256 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    unfold eta
    linarith
  -- pointwise domination by three Gaussians
  have hpt : ∀ s, Real.exp (β * hinge ϱ t s) * latDensity d s ≤
      c * (phi s + e * phi (s - 2 * β * t) + e * phi (s + 2 * β * t)) := by
    intro s
    have hφ : 0 ≤ Real.exp (5 / (d : ℝ)) * phi s := mul_nonneg (Real.exp_pos _).le (phi_nonneg s)
    calc Real.exp (β * hinge ϱ t s) * latDensity d s
        ≤ Real.exp (β * hinge ϱ t s) * (Real.exp (5 / d) * phi s) :=
          mul_le_mul_of_nonneg_left (hq s) (Real.exp_pos _).le
      _ ≤ Real.exp (β * (2 * t * max (|s| - t) 0) + 2 * eta) * (Real.exp (5 / d) * phi s) :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (beta_hinge_le (by linarith) hβ0 hβ1 (hsharp s))) hφ
      _ = c * (Real.exp (β * (2 * t * max (|s| - t) 0)) * phi s) := by
          rw [hc, Real.exp_add, Real.exp_add]
          ring
      _ ≤ c * (phi s + e * phi (s - 2 * β * t) + e * phi (s + 2 * β * t)) :=
          mul_le_mul_of_nonneg_left (tilt_le t β s) hc0.le
  have hmeas : Measurable (fun s => Real.exp (β * hinge ϱ t s) * latDensity d s) :=
    (Real.measurable_exp.comp (hcont.measurable.const_mul β)).mul (measurable_latDensity d)
  have hint : Integrable (fun s => Real.exp (β * hinge ϱ t s) * latDensity d s) := by
    refine (integrable_dom c (2 * β * t) e).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hqn s))]
    exact hpt s
  constructor
  · unfold angZ
    rw [← hq1]
    exact integral_mono_of_nonneg (ae_of_all _ hqn) hint
      (ae_of_all _ fun s => le_mul_of_one_le_left (hqn s)
        (Real.one_le_exp (mul_nonneg hβ0 (hh0 s))))
  · unfold angZ
    calc ∫ s, Real.exp (β * hinge ϱ t s) * latDensity d s
        ≤ ∫ s, c * (phi s + e * phi (s - 2 * β * t) + e * phi (s + 2 * β * t)) :=
          integral_mono hint (integrable_dom c (2 * β * t) e) hpt
      _ = c * (1 + e + e) := integral_dom c (2 * β * t) e
      _ ≤ 31 / 30 * 3 := by nlinarith [mul_nonneg hc0.le (sub_nonneg.mpr he1)]
      _ = 3.1 := by norm_num

/-! ## The normalizer `Z_u` -/

theorem measurable_capBump {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} {d : ℕ} {u : Point d}
    (hcont : Continuous (hinge ϱ t)) : Measurable (capBump ϱ χ d t u) := by
  unfold capBump
  exact (hχ.smooth.continuous.measurable.comp (measurable_norm.div_const _)).mul
    (hcont.measurable.comp (measurable_lat d u))

theorem capBump_nonneg {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} {d : ℕ} {u : Point d}
    (hh0 : ∀ s, 0 ≤ hinge ϱ t s) (x : Point d) : 0 ≤ capBump ϱ χ d t u x :=
  mul_nonneg (hχ.range _).1 (hh0 _)

theorem capZ_bounds {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} {d : ℕ} {u : Point d}
    (hcont : Continuous (hinge ϱ t)) (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2)
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    (hqn : ∀ s, 0 ≤ latDensity d s) (hZ1 : angZ ϱ d t 1 ≤ 3.1) :
    1 ≤ capZ ϱ χ d t u ∧ capZ ϱ χ d t u ≤ 3.1 := by
  have := gamma0_isProbabilityMeasure d
  have hbm : Measurable (capBump ϱ χ d t u) := measurable_capBump hχ hcont
  have hb0 : ∀ x, 0 ≤ capBump ϱ χ d t u x := capBump_nonneg hχ fun s => (hh s).1
  have hb1 : ∀ x, capBump ϱ χ d t u x ≤ hinge ϱ t (lat d u x) := by
    intro x
    unfold capBump
    exact mul_le_of_le_one_left (hh _).1 (hχ.range _).2
  have hem : Measurable (fun s => Real.exp (hinge ϱ t s)) := Real.measurable_exp.comp hcont.measurable
  have hI : Integrable (fun x => Real.exp (hinge ϱ t (lat d u x))) (gamma0 d) := by
    refine Integrable.of_bound (hem.comp (measurable_lat d u)).aestronglyMeasurable
      (Real.exp (4 * t ^ 2)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (hh _).2
  have hIb : Integrable (fun x => Real.exp (capBump ϱ χ d t u x)) (gamma0 d) := by
    refine hI.mono' (Real.measurable_exp.comp hbm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (hb1 x)
  constructor
  · unfold capZ
    calc (1 : ℝ) = ∫ _x : Point d, (1 : ℝ) ∂gamma0 d := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, Real.exp (capBump ϱ χ d t u x) ∂gamma0 d :=
          integral_mono (integrable_const _) hIb fun x => Real.one_le_exp (hb0 x)
  · unfold capZ
    calc ∫ x, Real.exp (capBump ϱ χ d t u x) ∂gamma0 d
        ≤ ∫ x, Real.exp (hinge ϱ t (lat d u x)) ∂gamma0 d :=
          integral_mono hIb hI fun x => Real.exp_le_exp.mpr (hb1 x)
      _ = ∫ s, Real.exp (hinge ϱ t s) * latDensity d s := integral_comp_lat hmap hqn hem
      _ = angZ ϱ d t 1 := by
          unfold angZ
          simp only [one_mul]
      _ ≤ 3.1 := hZ1

/-! ## The warm start -/

theorem gamma0_eq_withDensity {ϱ χ : ℝ → ℝ} {t : ℝ} {d : ℕ} {u : Point d}
    (hbm : Measurable (capBump ϱ χ d t u)) (hZ : 0 < capZ ϱ χ d t u) :
    gamma0 d = (capPi ϱ χ d t u).withDensity
      (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))) := by
  unfold capPi
  have h1 : Measurable
      (fun x => ENNReal.ofReal (Real.exp (capBump ϱ χ d t u x) / capZ ϱ χ d t u)) :=
    ((Real.measurable_exp.comp hbm).div_const _).ennreal_ofReal
  have h2 : Measurable
      (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))) :=
    ((Real.measurable_exp.comp hbm.neg).const_mul _).ennreal_ofReal
  have h3 : (fun x => ENNReal.ofReal (Real.exp (capBump ϱ χ d t u x) / capZ ϱ χ d t u)) *
      (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))) = 1 := by
    funext x
    have e1 : Real.exp (capBump ϱ χ d t u x) / capZ ϱ χ d t u *
        (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x)) = 1 := by
      rw [Real.exp_neg]
      field_simp
    rw [Pi.mul_apply, Pi.one_apply,
      ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ.le), e1, ENNReal.ofReal_one]
  rw [← withDensity_mul _ h1 h2, h3, withDensity_one]

theorem isWarm_of_eq_withDensity {d : ℕ} {ν π : Measure (Point d)} [SigmaFinite π]
    {g : Point d → ℝ} {M : ℝ} (hg : Measurable g)
    (h : ν = π.withDensity (fun x => ENNReal.ofReal (g x))) (hM : ∀ x, g x ≤ M) :
    IsWarm ν π M := by
  subst h
  refine ⟨withDensity_absolutelyContinuous _ _, ?_⟩
  filter_upwards [Measure.rnDeriv_withDensity π hg.ennreal_ofReal] with x hx
  rw [hx]
  exact ENNReal.ofReal_le_ofReal (hM x)

theorem exists_unit {d : ℕ} (hd : 1 ≤ d) : ∃ u : Point d, ‖u‖ = 1 :=
  ⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), by simp⟩

/-- Lemma 8.6 for one pair `(t, d)`, from the properties of the hinge and the law of the
latitude. -/
theorem main_step {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} (ht : 4 ≤ t) {d : ℕ}
    (hd : 256 ≤ d) (hcont : Continuous (hinge ϱ t))
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2)
    (hsharp : ∀ s, |hinge ϱ t s - sharpHinge t s| ≤ 2 * eta)
    (h85 : ∀ u : Point d, ‖u‖ = 1 →
      (gamma0 d).map (lat d u) = volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)) ∧
        ∀ s, latDensity d s ≤ Real.exp (5 / d) * phi s) :
    (∀ β : ℝ, 0 ≤ β → β ≤ 1 → 1 ≤ angZ ϱ d t β ∧ angZ ϱ d t β ≤ 3.1) ∧
      ∀ u : Point d, ‖u‖ = 1 →
        (1 ≤ capZ ϱ χ d t u ∧ capZ ϱ χ d t u ≤ 3.1) ∧
        gamma0 d = (capPi ϱ χ d t u).withDensity
          (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))) ∧
        (∀ x, capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x) ≤ 3.1) ∧
        IsWarm (gamma0 d) (capPi ϱ χ d t u) 3.1 := by
  obtain ⟨u0, hu0⟩ := exists_unit (d := d) (by omega)
  have hqn : ∀ s, 0 ≤ latDensity d s := latDensity_nonneg (by omega)
  have hq1 : ∫ s, latDensity d s = 1 := integral_latDensity (h85 u0 hu0).1 hqn
  have hang : ∀ β : ℝ, 0 ≤ β → β ≤ 1 → 1 ≤ angZ ϱ d t β ∧ angZ ϱ d t β ≤ 3.1 :=
    fun β hβ0 hβ1 =>
      angZ_bounds ht hd hcont (fun s => (hh s).1) hsharp (h85 u0 hu0).2 hq1 hβ0 hβ1
  refine ⟨hang, fun u hu => ?_⟩
  have := gamma0_isProbabilityMeasure d
  have hZ := capZ_bounds (χ := χ) hχ hcont hh (h85 u hu).1 hqn (hang 1 zero_le_one le_rfl).2
  have hbm : Measurable (capBump ϱ χ d t u) := measurable_capBump hχ hcont
  have hγ := gamma0_eq_withDensity hbm (lt_of_lt_of_le one_pos hZ.1)
  have hbound : ∀ x, capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x) ≤ 3.1 := by
    intro x
    have h1 : Real.exp (-capBump ϱ χ d t u x) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact capBump_nonneg hχ (fun s => (hh s).1) x
    calc capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x) ≤ capZ ϱ χ d t u * 1 :=
          mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one hZ.1)
      _ ≤ 3.1 := by rw [mul_one]; exact hZ.2
  have hwarm : IsWarm (gamma0 d) (capPi ϱ χ d t u) 3.1 := by
    have : SigmaFinite (capPi ϱ χ d t u) := by
      unfold capPi
      infer_instance
    exact isWarm_of_eq_withDensity ((Real.measurable_exp.comp hbm.neg).const_mul _) hγ hbound
  exact ⟨hZ, hγ, hbound, hwarm⟩

end SampQueryLB.LSISampling.Normalizers

open SampQueryLB.LSISampling SampQueryLB.LSISampling.Normalizers

theorem solution (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      (∀ β : ℝ, 0 ≤ β → β ≤ 1 → 1 ≤ angZ ϱ d t β ∧ angZ ϱ d t β ≤ 3.1) ∧
      ∀ u : Point d, ‖u‖ = 1 →
        (1 ≤ capZ ϱ χ d t u ∧ capZ ϱ χ d t u ≤ 3.1) ∧
        gamma0 d = (capPi ϱ χ d t u).withDensity
          (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))) ∧
        (∀ x, capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x) ≤ 3.1) ∧
        IsWarm (gamma0 d) (capPi ϱ χ d t u) 3.1 := by
  obtain ⟨C, -, h82⟩ := lemma_8_2 ϱ hϱ
  obtain ⟨D5, hD5, cm, -, cp, -, h85⟩ := lemma_8_5
  refine ⟨max D5 1, lt_max_of_lt_left hD5, fun t ht d hd => ?_⟩
  have ht4 : (256 : ℝ) ≤ t ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ht 4
    norm_num at h
    exact h
  have ht0 : (0 : ℝ) ≤ t ^ 4 := by positivity
  have hd5 : D5 * t ^ 4 ≤ (d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left D5 1) ht0) hd
  have hd1 : (256 : ℝ) ≤ (d : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (le_max_right D5 1) ht0
    linarith
  obtain ⟨hc, -, hrange, -, -, -, hsharp, -, -⟩ := h82 t ht
  exact main_step hχ ht (by exact_mod_cast hd1) hc.continuous hrange hsharp
    (fun u hu => ⟨(h85 t ht d hd5 u hu).1, (h85 t ht d hd5 u hu).2.1⟩)
