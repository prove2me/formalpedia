-- Prove2me | Definitions.hex_ff.hex_24.Def_GevreyGibbsSep_QLibGrid
-- name    : GevreyGibbsSep_QLibGrid
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T13:15:14.563714+00:00
-- url     : https://prove2.me/theorems/ff24adb2-2558-5eb5-b591-3de5e2a68bbb
-- title:
--   Jittered grid law versus the Gibbs measure
-- statement:
--   Divide $[0,2\pi)^d$ into $G^d$ boxes of side $h=2\pi/G$. The jittered grid law with weights $\propto e^{-Q_i}$ picks box $i$ with that probability and then a uniform point of the box, mapped to the torus.
--
--   If $V$ is periodic and smooth with $|\partial_kV|\le\mathrm{Lip}$ and $|Q_i-(V(\text{corner}_i)-V(0))|\le\eta$, then
--   $$\mathrm{TV}\big(\text{grid law},\ \mathrm{gibbs}(V)\big)\le e^{2(\eta+d\,\mathrm{Lip}\,h)}-1 .$$
--   Also included: Gibbs measures of continuous potentials are probability measures, and a set-wise bound implies a TV bound.
-- source:
--   arXiv:2608.24527, Provable Quantum-Classical Separation for Continuous Gibbs Sampling (STOC 2027 paper 68), Theorem 2 / Eq. (8): quantum upper bound via Grover-amplified rejection sampling; supporting library for the child theorem GevreyGibbsSep.quantum_upper_bound

import Mathlib
import Definitions.hex_15.hex_cb.Def_GevreyGibbsSep_gibbs
import Definitions.hex_76.hex_06.Def_GevreyGibbsSep_tv
import Definitions.hex_86.hex_5b.Def_GevreyGibbsSep_Torus
import Definitions.hex_73.hex_b6.Def_GevreyGibbsSep_toTorus
import Definitions.hex_d1.hex_cb.Def_GevreyGibbsSep_periodCube
import Definitions.hex_e8.hex_f2.Def_GevreyGibbsSep_partitionFn
import Definitions.hex_57.hex_d8.Def_GevreyGibbsSep_IsPeriodicSmooth

section
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace GevreyGibbsSep.QT

def gridBox (d G : ℕ) (i : Fin d → Fin G) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun k => Set.Ico ((i k : ℝ) * (2 * Real.pi / G)) (((i k : ℝ) + 1) * (2 * Real.pi / G)))

noncomputable def corner (d G : ℕ) (i : Fin d → Fin G) : Fin d → ℝ := fun k => (i k : ℝ) * (2 * Real.pi / G)

theorem measurableSet_gridBox (d G : ℕ) (i : Fin d → Fin G) : MeasurableSet (gridBox d G i) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem h_pos {G : ℕ} (hG : 1 ≤ G) : 0 < 2 * Real.pi / G := by
  have : (0 : ℝ) < G := by exact_mod_cast hG
  positivity

theorem volume_gridBox (d G : ℕ) (hG : 1 ≤ G) (i : Fin d → Fin G) :
    volume (gridBox d G i) = ENNReal.ofReal ((2 * Real.pi / G) ^ d) := by
  rw [gridBox, Real.volume_pi_Ico]
  have : ∀ k : Fin d, ((i k : ℝ) + 1) * (2 * Real.pi / G) - (i k : ℝ) * (2 * Real.pi / G)
      = 2 * Real.pi / G := fun k => by ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (h_pos hG).le]

theorem gridBox_subset_cube (d G : ℕ) (hG : 1 ≤ G) (i : Fin d → Fin G) :
    gridBox d G i ⊆ periodCube d := by
  intro x hx
  simp only [gridBox, periodCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at hx ⊢
  intro k
  have hh := h_pos hG
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  have hi : ((i k : ℕ) : ℝ) + 1 ≤ G := by exact_mod_cast (i k).isLt
  obtain ⟨h1, h2⟩ := hx k
  constructor
  · exact le_trans (by positivity) h1
  · calc x k < ((i k : ℝ) + 1) * (2 * Real.pi / G) := h2
      _ ≤ (G : ℝ) * (2 * Real.pi / G) := by gcongr
      _ = 2 * Real.pi := by field_simp

theorem mem_gridBox_iff_floor (d G : ℕ) (hG : 1 ≤ G) (i : Fin d → Fin G) (x : Fin d → ℝ)
    (hx : x ∈ gridBox d G i) (k : Fin d) : ⌊x k / (2 * Real.pi / G)⌋₊ = (i k : ℕ) := by
  have hh := h_pos hG
  simp only [gridBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at hx
  obtain ⟨h1, h2⟩ := hx k
  rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) h1) hh.le)]
  constructor
  · rw [le_div_iff₀ hh]; exact h1
  · rw [div_lt_iff₀ hh]; exact h2

theorem gridBox_disjoint (d G : ℕ) (hG : 1 ≤ G) :
    Pairwise (Function.onFun Disjoint (gridBox d G)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  apply hij
  funext k
  apply Fin.ext
  rw [← mem_gridBox_iff_floor d G hG i x hxi k, mem_gridBox_iff_floor d G hG j x hxj k]

theorem cube_eq_iUnion (d G : ℕ) (hG : 1 ≤ G) :
    periodCube d = ⋃ i, gridBox d G i := by
  apply Set.Subset.antisymm
  · intro x hx
    have hh := h_pos hG
    have hGr : (0 : ℝ) < G := by exact_mod_cast hG
    simp only [periodCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at hx
    have hlt : ∀ k, ⌊x k / (2 * Real.pi / G)⌋₊ < G := by
      intro k
      rw [Nat.floor_lt (div_nonneg (hx k).1 hh.le), div_lt_iff₀ hh]
      calc x k < 2 * Real.pi := (hx k).2
        _ = (G : ℝ) * (2 * Real.pi / G) := by field_simp
    refine Set.mem_iUnion.2 ⟨fun k => ⟨_, hlt k⟩, ?_⟩
    simp only [gridBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
    intro k
    have h0 : 0 ≤ x k / (2 * Real.pi / G) := div_nonneg (hx k).1 hh.le
    constructor
    · rw [← le_div_iff₀ hh]; exact Nat.floor_le h0
    · rw [← div_lt_iff₀ hh]; exact Nat.lt_floor_add_one _
  · exact Set.iUnion_subset (gridBox_subset_cube d G hG)

theorem V_sub_corner (d G : ℕ) (hG : 1 ≤ G) (V : (Fin d → ℝ) → ℝ) (hV : IsPeriodicSmooth V)
    (Lip : ℝ) (hLip0 : 0 ≤ Lip)
    (hLip : ∀ x : Fin d → ℝ, ∀ k : Fin d, |fderiv ℝ V x (Pi.single k 1)| ≤ Lip)
    (i : Fin d → Fin G) (y : Fin d → ℝ) (hy : y ∈ gridBox d G i) :
    |V y - V (corner d G i)| ≤ d * Lip * (2 * Real.pi / G) := by
  have hdiff : Differentiable ℝ V := hV.1.differentiable (by simp)
  have hbound : ∀ x ∈ (Set.univ : Set (Fin d → ℝ)), ‖fderiv ℝ V x‖ ≤ d * Lip := by
    intro x _
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hv : v = ∑ k, v k • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul]
    calc ‖∑ k, v k * fderiv ℝ V x (Pi.single k 1)‖
        ≤ ∑ k, ‖v k * fderiv ℝ V x (Pi.single k 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, ‖∑ k, v k • (Pi.single k (1 : ℝ) : Fin d → ℝ)‖ * Lip := by
          apply Finset.sum_le_sum; intro k _
          rw [norm_mul, ← hv]
          apply mul_le_mul (norm_le_pi_norm v k) (by rw [Real.norm_eq_abs]; exact hLip x k)
            (norm_nonneg _) (norm_nonneg _)
      _ = d * Lip * ‖∑ k, v k • (Pi.single k (1 : ℝ) : Fin d → ℝ)‖ := by
          simp; ring
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hdiff x) hbound
    convex_univ (Set.mem_univ (corner d G i)) (Set.mem_univ y)
  rw [Real.norm_eq_abs] at h
  refine le_trans h ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := h_pos hG
  rw [pi_norm_le_iff_of_nonneg hh.le]
  intro k
  simp only [gridBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at hy
  obtain ⟨h1, h2⟩ := hy k
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  simp only [corner]
  constructor <;> nlinarith

theorem measurable_toTorus (d : ℕ) : Measurable (toTorus : (Fin d → ℝ) → Torus d) := by
  apply Continuous.measurable
  exact continuous_pi (fun i => (continuous_quotient_mk').comp (continuous_apply i))

theorem measurableSet_cube (d : ℕ) : MeasurableSet (periodCube d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem integrableOn_cube {d : ℕ} (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) :
    IntegrableOn f (periodCube d) := by
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.Icc (0:ℝ) (2 * Real.pi))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  exact (hf.continuousOn.integrableOn_compact hK).mono_set
    (Set.pi_mono (fun _ _ => Set.Ico_subset_Icc_self))

theorem partitionFn_nonneg {d : ℕ} (V : (Fin d → ℝ) → ℝ) : 0 ≤ partitionFn V :=
  setIntegral_nonneg (measurableSet_cube d) (fun x _ => (Real.exp_pos _).le)

theorem gibbs_apply {d : ℕ} (V : (Fin d → ℝ) → ℝ) (hV : Continuous V) (S : Set (Torus d))
    (hS : MeasurableSet S) :
    gibbs V S = ENNReal.ofReal
      (∫ x in toTorus ⁻¹' S ∩ periodCube d, Real.exp (- V x) / partitionFn V) := by
  have hA : MeasurableSet (toTorus ⁻¹' S : Set (Fin d → ℝ)) := measurable_toTorus d hS
  have hc : Continuous (fun x => Real.exp (- V x) / partitionFn V) := by fun_prop
  rw [gibbs, Measure.map_apply (measurable_toTorus d) hS, withDensity_apply _ hA,
    Measure.restrict_restrict hA, ofReal_integral_eq_lintegral_ofReal]
  · exact (integrableOn_cube _ hc).mono_set Set.inter_subset_right
  · exact ae_of_all _ (fun x => div_nonneg (Real.exp_pos _).le (partitionFn_nonneg V))

theorem partitionFn_pos {d : ℕ} (V : (Fin d → ℝ) → ℝ) (hV : Continuous V) : 0 < partitionFn V := by
  unfold partitionFn
  haveI : NeZero (volume.restrict (periodCube d)) := ⟨by
    rw [Ne, Measure.restrict_eq_zero, periodCube, Real.volume_pi_Ico]
    simp [Finset.prod_eq_zero_iff, Real.pi_pos]⟩
  exact integral_exp_pos (integrableOn_cube _ (by fun_prop))

theorem gibbs_isProb_of_continuous {d : ℕ} (V : (Fin d → ℝ) → ℝ) (hV : Continuous V) :
    IsProbabilityMeasure (gibbs V) := by
  constructor
  rw [gibbs_apply V hV _ MeasurableSet.univ, Set.preimage_univ, Set.univ_inter, integral_div]
  rw [show ∫ x in periodCube d, Real.exp (-V x) = partitionFn V from rfl,
    div_self (partitionFn_pos V hV).ne', ENNReal.ofReal_one]

theorem gibbs_isProbabilityMeasure {d : ℕ} (V : (Fin d → ℝ) → ℝ) (hV : IsPeriodicSmooth V) :
    IsProbabilityMeasure (gibbs V) :=
  gibbs_isProb_of_continuous V (hV.1.continuous)

theorem tv_le {d : ℕ} (μ ν : Measure (Torus d)) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ S, MeasurableSet S → |(μ S).toReal - (ν S).toReal| ≤ c) : tv μ ν ≤ c :=
  Real.iSup_le (fun S => Real.iSup_le (fun hS => h S hS) hc) hc

noncomputable def jitterM (d G : ℕ) (i : Fin d → Fin G) : Measure (Torus d) :=
  Measure.map toTorus
    (ENNReal.ofReal (((2 * Real.pi / G) ^ d)⁻¹) • volume.restrict (gridBox d G i))

theorem jitterM_apply (d G : ℕ) (i : Fin d → Fin G) (S : Set (Torus d)) (hS : MeasurableSet S) :
    jitterM d G i S =
      ENNReal.ofReal (((2 * Real.pi / G) ^ d)⁻¹) * volume (toTorus ⁻¹' S ∩ gridBox d G i) := by
  rw [jitterM, Measure.map_apply (measurable_toTorus d) hS, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurable_toTorus d hS)]

theorem jitterM_prob (d G : ℕ) (hG : 1 ≤ G) (i : Fin d → Fin G) :
    IsProbabilityMeasure (jitterM d G i) := by
  constructor
  have hh := h_pos hG
  rw [jitterM_apply d G i _ MeasurableSet.univ, Set.preimage_univ, Set.univ_inter,
    volume_gridBox d G hG i, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

noncomputable def jitter (d G : ℕ) (hG : 1 ≤ G) (i : Fin d → Fin G) : ProbabilityMeasure (Torus d) :=
  ⟨jitterM d G i, jitterM_prob d G hG i⟩

noncomputable def gridLaw (d G : ℕ) (hG : 1 ≤ G) (Q : (Fin d → Fin G) → ℝ) : Measure (Torus d) :=
  ∑ i, ENNReal.ofReal (Real.exp (- Q i) / ∑ i', Real.exp (- Q i')) • (jitter d G hG i : Measure (Torus d))

noncomputable def gridDens (d G : ℕ) (Q : (Fin d → Fin G) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, (gridBox d G i).indicator
    (fun _ => Real.exp (- Q i) / (∑ i', Real.exp (- Q i')) / (2 * Real.pi / G) ^ d) x

theorem sumExp_pos {d G : ℕ} (hG : 1 ≤ G) (Q : (Fin d → Fin G) → ℝ) :
    0 < ∑ i', Real.exp (- Q i') := by
  haveI : Nonempty (Fin d → Fin G) := ⟨fun _ => ⟨0, by omega⟩⟩
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem gridDens_nonneg (d G : ℕ) (hG : 1 ≤ G) (Q : (Fin d → Fin G) → ℝ) (x : Fin d → ℝ) :
    0 ≤ gridDens d G Q x := by
  have hh := h_pos hG
  have hS := sumExp_pos hG Q
  apply Finset.sum_nonneg; intro i _
  apply Set.indicator_nonneg; intro _ _
  positivity

theorem gridDens_on_box (d G : ℕ) (hG : 1 ≤ G) (Q : (Fin d → Fin G) → ℝ) (j : Fin d → Fin G)
    (y : Fin d → ℝ) (hy : y ∈ gridBox d G j) :
    gridDens d G Q y = Real.exp (- Q j) / (∑ i', Real.exp (- Q i')) / (2 * Real.pi / G) ^ d := by
  unfold gridDens
  rw [Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hy _
  · intro b _ hb
    have : y ∉ gridBox d G b := fun hyb =>
      Set.disjoint_left.1 (gridBox_disjoint d G hG hb) hyb hy
    simp [Set.indicator, this]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem volumeReal_gridBox (d G : ℕ) (hG : 1 ≤ G) (i : Fin d → Fin G) :
    volume.real (gridBox d G i) = (2 * Real.pi / G) ^ d := by
  rw [measureReal_def, volume_gridBox d G hG i, ENNReal.toReal_ofReal (by have := h_pos hG; positivity)]

theorem indicator_integrable (d G : ℕ) (hG : 1 ≤ G) (i : Fin d → Fin G) (c : ℝ) :
    Integrable ((gridBox d G i).indicator (fun _ => c)) := by
  apply IntegrableOn.integrable_indicator _ (measurableSet_gridBox d G i)
  exact integrableOn_const (by rw [volume_gridBox d G hG i]; exact ENNReal.ofReal_ne_top)

theorem gridDens_integrable (d G : ℕ) (hG : 1 ≤ G) (Q : (Fin d → Fin G) → ℝ) :
    Integrable (gridDens d G Q) := by
  unfold gridDens
  exact integrable_finsetSum _ (fun i _ => indicator_integrable d G hG i _)

theorem gridDens_setIntegral (d G : ℕ) (hG : 1 ≤ G) (Q : (Fin d → Fin G) → ℝ) (T : Set (Fin d → ℝ)) :
    ∫ x in T, gridDens d G Q x = ∑ i, volume.real (gridBox d G i ∩ T) *
      (Real.exp (- Q i) / (∑ i', Real.exp (- Q i')) / (2 * Real.pi / G) ^ d) := by
  unfold gridDens
  rw [integral_finsetSum _ (fun i _ => (indicator_integrable d G hG i _).integrableOn)]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_indicator_const _ (measurableSet_gridBox d G i), measureReal_restrict_apply
    (measurableSet_gridBox d G i), smul_eq_mul]

theorem gridDens_cube (d G : ℕ) (hG : 1 ≤ G) (Q : (Fin d → Fin G) → ℝ) :
    ∫ x in periodCube d, gridDens d G Q x = 1 := by
  rw [gridDens_setIntegral d G hG Q]
  have hh := h_pos hG
  have hS := sumExp_pos hG Q
  have : ∀ i, volume.real (gridBox d G i ∩ periodCube d) *
      (Real.exp (- Q i) / (∑ i', Real.exp (- Q i')) / (2 * Real.pi / G) ^ d)
      = Real.exp (- Q i) / (∑ i', Real.exp (- Q i')) := by
    intro i
    rw [Set.inter_eq_left.2 (gridBox_subset_cube d G hG i), volumeReal_gridBox d G hG i]
    field_simp
  simp only [this]
  rw [← Finset.sum_div, div_self hS.ne']

theorem gridLaw_toReal (d G : ℕ) (hG : 1 ≤ G) (Q : (Fin d → Fin G) → ℝ) (S : Set (Torus d))
    (hS : MeasurableSet S) :
    (gridLaw d G hG Q S).toReal = ∫ x in toTorus ⁻¹' S ∩ periodCube d, gridDens d G Q x := by
  rw [gridDens_setIntegral d G hG Q, gridLaw, Measure.finsetSum_apply]
  have hj : ∀ i, (jitter d G hG i : Measure (Torus d)) S =
      ENNReal.ofReal (((2 * Real.pi / G) ^ d)⁻¹) * volume (toTorus ⁻¹' S ∩ gridBox d G i) :=
    fun i => jitterM_apply d G i S hS
  have hfin : ∀ i, volume (toTorus ⁻¹' S ∩ gridBox d G i) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top (by rw [volume_gridBox d G hG i]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  simp only [Measure.smul_apply, smul_eq_mul, hj]
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)))]
  apply Finset.sum_congr rfl; intro i _
  have hh := h_pos hG
  have hSp := sumExp_pos hG Q
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  have hset : gridBox d G i ∩ (toTorus ⁻¹' S ∩ periodCube d) = toTorus ⁻¹' S ∩ gridBox d G i := by
    ext x; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, gridBox_subset_cube d G hG i h2⟩
  rw [hset, measureReal_def]
  field_simp

theorem exp_sandwich (d G : ℕ) (hG : 1 ≤ G) (V : (Fin d → ℝ) → ℝ) (hV : IsPeriodicSmooth V)
    (Lip : ℝ) (hLip0 : 0 ≤ Lip)
    (hLip : ∀ x : Fin d → ℝ, ∀ k : Fin d, |fderiv ℝ V x (Pi.single k 1)| ≤ Lip)
    (Q : (Fin d → Fin G) → ℝ) (η : ℝ) (hQ : ∀ i, |Q i - (V (corner d G i) - V 0)| ≤ η)
    (y : Fin d → ℝ) (hy : y ∈ periodCube d) :
    Real.exp (-(η + d * Lip * (2 * Real.pi / G))) *
        (Real.exp (- V 0) * (∑ i', Real.exp (- Q i')) * (2 * Real.pi / G) ^ d) * gridDens d G Q y
      ≤ Real.exp (- V y) ∧
    Real.exp (- V y) ≤ Real.exp (η + d * Lip * (2 * Real.pi / G)) *
        (Real.exp (- V 0) * (∑ i', Real.exp (- Q i')) * (2 * Real.pi / G) ^ d) * gridDens d G Q y := by
  rw [cube_eq_iUnion d G hG, Set.mem_iUnion] at hy
  obtain ⟨j, hj⟩ := hy
  rw [gridDens_on_box d G hG Q j y hj]
  have hh := h_pos hG
  have hS := sumExp_pos hG Q
  have hK : Real.exp (- V 0) * (∑ i', Real.exp (- Q i')) * (2 * Real.pi / G) ^ d *
      (Real.exp (- Q j) / (∑ i', Real.exp (- Q i')) / (2 * Real.pi / G) ^ d)
      = Real.exp (- V 0) * Real.exp (- Q j) := by
    field_simp
  have h1 := V_sub_corner d G hG V hV Lip hLip0 hLip j y hj
  have h2 := hQ j
  rw [abs_le] at h1 h2
  set u := V y - V 0 - Q j with hu
  have hey : Real.exp (- V y) = Real.exp (- V 0) * Real.exp (- Q j) * Real.exp (- u) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hu]; ring
  have hE : 0 < Real.exp (- V 0) * Real.exp (- Q j) := by positivity
  rw [mul_assoc (Real.exp (-(η + _))), mul_assoc (Real.exp (η + _)), hK, hey]
  have hlo := Real.exp_le_exp.2 (show -(η + d * Lip * (2 * Real.pi / G)) ≤ -u by linarith)
  have hhi := Real.exp_le_exp.2 (show -u ≤ η + d * Lip * (2 * Real.pi / G) by linarith)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo hE.le]
  · nlinarith [mul_le_mul_of_nonneg_left hhi hE.le]

theorem tv_gridLaw (d G : ℕ) (hG : 1 ≤ G) (V : (Fin d → ℝ) → ℝ) (hV : IsPeriodicSmooth V)
    (Lip : ℝ) (hLip0 : 0 ≤ Lip)
    (hLip : ∀ x : Fin d → ℝ, ∀ k : Fin d, |fderiv ℝ V x (Pi.single k 1)| ≤ Lip)
    (Q : (Fin d → Fin G) → ℝ) (η : ℝ) (hQ : ∀ i, |Q i - (V (corner d G i) - V 0)| ≤ η) :
    tv (gridLaw d G hG Q) (gibbs V) ≤ Real.exp (2 * (η + d * Lip * (2 * Real.pi / G))) - 1 := by
  have hh := h_pos hG
  have hS := sumExp_pos hG Q
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (hQ (fun _ => ⟨0, by omega⟩))
  have hcont : Continuous V := hV.1.continuous
  set δ := η + d * Lip * (2 * Real.pi / G) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  set K := Real.exp (- V 0) * (∑ i', Real.exp (- Q i')) * (2 * Real.pi / G) ^ d with hKdef
  have hK : 0 < K := by positivity
  set Z := partitionFn V with hZdef
  have hgI := gridDens_integrable d G hG Q
  have hcube := gridDens_cube d G hG Q
  have hfI : IntegrableOn (fun x => Real.exp (- V x)) (periodCube d) := integrableOn_cube _ (by fun_prop)

  have hZlo : Real.exp (-δ) * K ≤ Z := by
    have := setIntegral_mono_on ((hgI.const_mul (Real.exp (-δ) * K)).integrableOn) hfI
      (measurableSet_cube d)
      (fun y hy => (exp_sandwich d G hG V hV Lip hLip0 hLip Q η hQ y hy).1)
    rwa [integral_const_mul, hcube, mul_one] at this
  have hZhi : Z ≤ Real.exp δ * K := by
    have := setIntegral_mono_on hfI ((hgI.const_mul (Real.exp δ * K)).integrableOn)
      (measurableSet_cube d)
      (fun y hy => (exp_sandwich d G hG V hV Lip hLip0 hLip Q η hQ y hy).2)
    rwa [integral_const_mul, hcube, mul_one] at this
  have hZ : 0 < Z := lt_of_lt_of_le (by positivity) hZlo

  have e1 := Real.add_one_le_exp (-(2 * δ))
  have e2 := Real.add_one_le_exp (2 * δ)
  have hpt : ∀ x ∈ periodCube d,
      |gridDens d G Q x - Real.exp (- V x) / Z| ≤ (Real.exp (2 * δ) - 1) * gridDens d G Q x := by
    intro x hx
    obtain ⟨s1, s2⟩ := exp_sandwich d G hG V hV Lip hLip0 hLip Q η hQ x hx
    have s1' : Real.exp (-δ) * K * gridDens d G Q x ≤ Real.exp (- V x) := s1
    have s2' : Real.exp (- V x) ≤ Real.exp δ * K * gridDens d G Q x := s2
    have hg0 := gridDens_nonneg d G hG Q x
    have hhi : Real.exp (- V x) / Z ≤ Real.exp (2 * δ) * gridDens d G Q x := by
      rw [div_le_iff₀ hZ]
      calc Real.exp (- V x) ≤ Real.exp δ * K * gridDens d G Q x := s2'
        _ = Real.exp (2 * δ) * gridDens d G Q x * (Real.exp (-δ) * K) := by
          have h2 : Real.exp (2 * δ) * Real.exp (-δ) = Real.exp δ := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination (-(K * gridDens d G Q x)) * h2
        _ ≤ Real.exp (2 * δ) * gridDens d G Q x * Z := by
          apply mul_le_mul_of_nonneg_left hZlo; positivity
    have hlo : Real.exp (-(2 * δ)) * gridDens d G Q x ≤ Real.exp (- V x) / Z := by
      rw [le_div_iff₀ hZ]
      calc Real.exp (-(2 * δ)) * gridDens d G Q x * Z
          ≤ Real.exp (-(2 * δ)) * gridDens d G Q x * (Real.exp δ * K) := by
            apply mul_le_mul_of_nonneg_left hZhi; positivity
        _ = Real.exp (-δ) * K * gridDens d G Q x := by
          have h3 : Real.exp (-(2 * δ)) * Real.exp δ = Real.exp (-δ) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination (K * gridDens d G Q x) * h3
        _ ≤ Real.exp (- V x) := s1'
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right e2 hg0]
    · nlinarith [mul_le_mul_of_nonneg_right e1 hg0, mul_le_mul_of_nonneg_right e2 hg0]
  have hc0 : 0 ≤ Real.exp (2 * δ) - 1 := by linarith
  apply tv_le _ _ _ hc0
  intro S hSm
  have hT : MeasurableSet (toTorus ⁻¹' S ∩ periodCube d) :=
    (measurable_toTorus d hSm).inter (measurableSet_cube d)
  have hTc : toTorus ⁻¹' S ∩ periodCube d ⊆ periodCube d := Set.inter_subset_right
  have hfT : IntegrableOn (fun x => Real.exp (- V x) / Z) (toTorus ⁻¹' S ∩ periodCube d) :=
    (show IntegrableOn (fun x => Real.exp (- V x) / Z) (periodCube d) volume from hfI.div_const Z).mono_set hTc
  have hgT : IntegrableOn (gridDens d G Q) (toTorus ⁻¹' S ∩ periodCube d) := hgI.integrableOn
  rw [gridLaw_toReal d G hG Q S hSm, gibbs_apply V hcont S hSm,
    ENNReal.toReal_ofReal (setIntegral_nonneg hT (fun x _ => div_nonneg (Real.exp_pos _).le hZ.le)),
    ← integral_sub hgT hfT]
  calc |∫ x in toTorus ⁻¹' S ∩ periodCube d, (gridDens d G Q x - Real.exp (- V x) / Z)|
      ≤ ∫ x in toTorus ⁻¹' S ∩ periodCube d, |gridDens d G Q x - Real.exp (- V x) / Z| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in toTorus ⁻¹' S ∩ periodCube d, (Real.exp (2 * δ) - 1) * gridDens d G Q x :=
        setIntegral_mono_on (hgT.sub hfT).abs (hgT.const_mul _) hT (fun x hx => hpt x (hTc hx))
    _ = (Real.exp (2 * δ) - 1) * ∫ x in toTorus ⁻¹' S ∩ periodCube d, gridDens d G Q x :=
        integral_const_mul _ _
    _ ≤ (Real.exp (2 * δ) - 1) * ∫ x in periodCube d, gridDens d G Q x := by
        apply mul_le_mul_of_nonneg_left _ hc0
        exact setIntegral_mono_set hgI.integrableOn
          (ae_of_all _ (fun x => gridDens_nonneg d G hG Q x)) hTc.eventuallyLE
    _ = Real.exp (2 * δ) - 1 := by rw [hcube, mul_one]

end GevreyGibbsSep.QT
end


