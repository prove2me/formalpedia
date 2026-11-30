-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.tv_le_leverage_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:47:11.537134+00:00
-- url     : https://prove2.me/submissions/b5eae030-1350-4fac-b9df-677644c68860

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Definitions.hex_d0.hex_58.Def_WeightedSpectralSketch_LowerBound_Leverage
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat
import Theorems.hex_c8.hex_ae.Thm_FoundationsRL_DECLower_sq_tvDist_le_hellingerSq_le_klDiv
import Theorems.hex_b8.hex_51.Thm_WeightedSpectralSketch_LowerBound_hellinger_tensorization
import Theorems.hex_7e.hex_16.Thm_WeightedSpectralSketch_LowerBound_hellinger_shift

open MeasureTheory Matrix Set
open scoped ENNReal

namespace WeightedSpectralSketch.LowerBound.TVLAux

open FoundationsRL.DECLower

theorem hellingerSq_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    hellingerSq μ ν = hellingerSq ν μ := by
  unfold hellingerSq
  rw [add_comm ν μ]
  congr 1
  funext x
  congr 1
  ring

theorem hellingerSq_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (F : α ≃ᵐ β) (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    hellingerSq (μ.map F) (ν.map F) = hellingerSq μ ν := by
  unfold hellingerSq
  rw [← Measure.map_add _ _ F.measurable, lintegral_map_equiv]
  apply lintegral_congr_ae
  filter_upwards [F.measurableEmbedding.rnDeriv_map μ (μ + ν),
    F.measurableEmbedding.rnDeriv_map ν (μ + ν)] with x h1 h2
  simp only [h1, h2]

theorem tvDist_term_le_one {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Set α) :
    |(μ s).toReal - (ν s).toReal| ≤ 1 := by
  have h1 : (μ s).toReal ≤ 1 := by
    have := prob_le_one (μ := μ) (s := s)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have h2 : (ν s).toReal ≤ 1 := by
    have := prob_le_one (μ := ν) (s := s)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  rw [abs_le]
  constructor <;> linarith [ENNReal.toReal_nonneg (a := μ s), ENNReal.toReal_nonneg (a := ν s)]

theorem tvDist_bdd {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (Set.range fun s : {s : Set α // MeasurableSet s} =>
      |(μ s.1).toReal - (ν s.1).toReal|) :=
  ⟨1, by rintro _ ⟨s, rfl⟩; exact tvDist_term_le_one μ ν s.1⟩

theorem tvDist_le_one' {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : tvDist μ ν ≤ 1 := by
  unfold tvDist
  haveI : Nonempty {s : Set α // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  exact ciSup_le fun s => tvDist_term_le_one μ ν s.1

theorem tvDist_nonneg' {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : 0 ≤ tvDist μ ν := by
  unfold tvDist
  exact le_trans (abs_nonneg _) (le_ciSup (tvDist_bdd μ ν) ⟨∅, MeasurableSet.empty⟩)

theorem tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : α → β}
    (hg : Measurable g) : tvDist (μ.map g) (ν.map g) ≤ tvDist μ ν := by
  unfold tvDist
  haveI : Nonempty {s : Set β // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine ciSup_le fun s => ?_
  rw [Measure.map_apply hg s.2, Measure.map_apply hg s.2]
  exact le_ciSup (tvDist_bdd μ ν) ⟨g ⁻¹' s.1, hg s.2⟩

end WeightedSpectralSketch.LowerBound.TVLAux

namespace WeightedSpectralSketch.LowerBound.TVLAux

noncomputable def qd (z : ℝ) : ℝ := (z - 1 / 2) * (3 / 2 - z)

theorem noiseDensity_eq (z : ℝ) : noiseDensity z = Set.indicator (Icc (1 / 2 : ℝ) (3 / 2))
    (fun z => 30 * (z - 1 / 2) ^ 2 * (3 / 2 - z) ^ 2) z := rfl

theorem noiseDensity_nonneg (z : ℝ) : 0 ≤ noiseDensity z := by
  rw [noiseDensity_eq]
  apply Set.indicator_nonneg
  intro z _
  positivity

theorem noiseDensity_measurable : Measurable noiseDensity := by
  have : noiseDensity = Set.indicator (Icc (1 / 2 : ℝ) (3 / 2))
      (fun z => 30 * (z - 1 / 2) ^ 2 * (3 / 2 - z) ^ 2) := rfl
  rw [this]
  exact (by fun_prop : Measurable fun z : ℝ => 30 * (z - 1 / 2) ^ 2 * (3 / 2 - z) ^ 2).indicator
    measurableSet_Icc

theorem sqrt_noiseDensity (z : ℝ) : Real.sqrt (noiseDensity z) = Real.sqrt 30 * max 0 (qd z) := by
  rw [noiseDensity_eq]
  by_cases hz : z ∈ Icc (1 / 2 : ℝ) (3 / 2)
  · rw [Set.indicator_of_mem hz]
    have h1 : 0 ≤ z - 1 / 2 := by linarith [hz.1]
    have h2 : 0 ≤ 3 / 2 - z := by linarith [hz.2]
    have hq : 0 ≤ qd z := mul_nonneg h1 h2
    rw [max_eq_right hq, show 30 * (z - 1 / 2) ^ 2 * (3 / 2 - z) ^ 2 = 30 * (qd z) ^ 2 by
      unfold qd; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hq]
  · rw [Set.indicator_of_notMem hz]
    have hq : qd z ≤ 0 := by
      unfold qd
      simp only [mem_Icc, not_and_or, not_le] at hz
      rcases hz with h | h
      · nlinarith
      · nlinarith
    simp [max_eq_left hq]

theorem antideriv1 (x : ℝ) : HasDerivAt
    (fun x : ℝ => 30 * ((x - 1 / 2) ^ 3 / 3 - (x - 1 / 2) ^ 4 / 2 + (x - 1 / 2) ^ 5 / 5))
    (30 * (x - 1 / 2) ^ 2 * (3 / 2 - x) ^ 2) x := by
  have u := (hasDerivAt_id' x).sub_const (1 / 2 : ℝ)
  have := ((((u.fun_pow 3).div_const 3).sub ((u.fun_pow 4).div_const 2)).add
    ((u.fun_pow 5).div_const 5)).const_mul (30 : ℝ)
  refine this.congr_deriv ?_
  try simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  push_cast
  ring

theorem noise_integral : ∫ x in (1 / 2 : ℝ)..(3 / 2), 30 * (x - 1 / 2) ^ 2 * (3 / 2 - x) ^ 2 = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => antideriv1 x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

theorem noise_lintegral : ∫⁻ z, ENNReal.ofReal (noiseDensity z) = 1 := by
  have : (fun z => ENNReal.ofReal (noiseDensity z)) = Set.indicator (Icc (1 / 2 : ℝ) (3 / 2))
      (fun z => ENNReal.ofReal (30 * (z - 1 / 2) ^ 2 * (3 / 2 - z) ^ 2)) := by
    funext z
    rw [noiseDensity_eq]
    by_cases hz : z ∈ Icc (1 / 2 : ℝ) (3 / 2)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  rw [this, lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      noise_integral, ENNReal.ofReal_one]
  · exact (Continuous.integrableOn_Icc (by fun_prop))
  · exact Filter.Eventually.of_forall fun z => by positivity

instance noiseLaw_isProb : IsProbabilityMeasure noiseLaw := by
  constructor
  rw [noiseLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact noise_lintegral

theorem sqrt_noise_lipschitz (a b : ℝ) :
    LipschitzOnWith (Real.toNNReal (Real.sqrt 30 * (2 + 2 * (|a| + |b|))))
      (fun z => Real.sqrt (noiseDensity z)) (uIcc a b) := by
  apply LipschitzOnWith.of_dist_le'
  intro x hx y hy
  simp only [sqrt_noiseDensity, Real.dist_eq]
  have hxb : |x| ≤ |a| + |b| := by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hx; exact abs_le.2 ⟨by linarith [neg_abs_le a, hx.1, abs_nonneg b],
        by linarith [le_abs_self b, hx.2, abs_nonneg a]⟩
    · rw [uIcc_of_ge h] at hx; exact abs_le.2 ⟨by linarith [neg_abs_le b, hx.1, abs_nonneg a],
        by linarith [le_abs_self a, hx.2, abs_nonneg b]⟩
  have hyb : |y| ≤ |a| + |b| := by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hy; exact abs_le.2 ⟨by linarith [neg_abs_le a, hy.1, abs_nonneg b],
        by linarith [le_abs_self b, hy.2, abs_nonneg a]⟩
    · rw [uIcc_of_ge h] at hy; exact abs_le.2 ⟨by linarith [neg_abs_le b, hy.1, abs_nonneg a],
        by linarith [le_abs_self a, hy.2, abs_nonneg b]⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc |max 0 (qd x) - max 0 (qd y)| ≤ |qd x - qd y| := by
        rw [max_comm 0 (qd x), max_comm 0 (qd y)]; exact abs_max_sub_max_le_abs _ _ _
    _ = |x - y| * |2 - x - y| := by rw [← abs_mul]; unfold qd; ring_nf
    _ ≤ |x - y| * (2 + 2 * (|a| + |b|)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc |2 - x - y| ≤ |2 - x| + |y| := by
              rw [show 2 - x - y = (2 - x) + (-y) by ring]
              exact (abs_add_le _ _).trans (by rw [abs_neg])
          _ ≤ (2 + |x|) + |y| := by
              gcongr
              rw [show 2 - x = 2 + (-x) by ring]
              exact (abs_add_le _ _).trans (by rw [abs_neg]; norm_num)
          _ ≤ _ := by linarith
    _ = (2 + 2 * (|a| + |b|)) * |x - y| := by ring

theorem sqrt_noise_ac (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun z => Real.sqrt (noiseDensity z)) a b :=
  (sqrt_noise_lipschitz a b).absolutelyContinuousOnInterval

theorem deriv_sqrt_noise_ae : ∀ᵐ z ∂(volume : Measure ℝ),
    ENNReal.ofReal (deriv (fun z => Real.sqrt (noiseDensity z)) z ^ 2) =
      Set.indicator (Ioo (1 / 2 : ℝ) (3 / 2)) (fun z => ENNReal.ofReal (30 * (2 - 2 * z) ^ 2)) z := by
  have h1 : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ (1 / 2 : ℝ) := by
    simp [ae_iff]
  have h2 : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ (3 / 2 : ℝ) := by
    simp [ae_iff]
  filter_upwards [h1, h2] with z hz1 hz2
  have hf : (fun z => Real.sqrt (noiseDensity z)) = fun z => Real.sqrt 30 * max 0 (qd z) := by
    funext z; exact sqrt_noiseDensity z
  rw [hf]
  by_cases hin : z ∈ Ioo (1 / 2 : ℝ) (3 / 2)
  · rw [Set.indicator_of_mem hin]
    have hev : (fun z => Real.sqrt 30 * max 0 (qd z)) =ᶠ[nhds z] fun z => Real.sqrt 30 * qd z := by
      filter_upwards [isOpen_Ioo.mem_nhds hin] with w hw
      have : 0 ≤ qd w := by unfold qd; exact mul_nonneg (by linarith [hw.1]) (by linarith [hw.2])
      rw [max_eq_right this]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun z => Real.sqrt 30 * qd z) (Real.sqrt 30 * (2 - 2 * z)) z := by
      have u := ((hasDerivAt_id' z).sub_const (1 / 2 : ℝ)).mul ((hasDerivAt_const z (3 / 2 : ℝ)).sub
        (hasDerivAt_id' z))
      have := u.const_mul (Real.sqrt 30)
      refine this.congr_deriv ?_
      try simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
      ring
    rw [hd.deriv, mul_pow, Real.sq_sqrt (by norm_num)]
  · rw [Set.indicator_of_notMem hin]
    have hout : z < 1 / 2 ∨ 3 / 2 < z := by
      simp only [mem_Ioo, not_and_or, not_lt] at hin
      rcases hin with h | h
      · left; exact lt_of_le_of_ne h hz1
      · right; exact lt_of_le_of_ne h (Ne.symm hz2)
    have hev : (fun z => Real.sqrt 30 * max 0 (qd z)) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
      rcases hout with h | h
      · filter_upwards [Iio_mem_nhds h] with w hw
        have : qd w ≤ 0 := by unfold qd; simp only [mem_Iio] at hw; nlinarith
        simp [max_eq_left this]
      · filter_upwards [Ioi_mem_nhds h] with w hw
        have : qd w ≤ 0 := by unfold qd; simp only [mem_Ioi] at hw; nlinarith
        simp [max_eq_left this]
    rw [hev.deriv_eq]
    simp

theorem antideriv2 (x : ℝ) : HasDerivAt (fun x : ℝ => -40 * (1 - x) ^ 3) (30 * (2 - 2 * x) ^ 2) x := by
  have u := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
  have := (u.fun_pow 3).const_mul (-40 : ℝ)
  refine this.congr_deriv ?_
  try simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  push_cast; ring

theorem lintegral_deriv_sqrt_noise :
    ∫⁻ z, ENNReal.ofReal (deriv (fun z => Real.sqrt (noiseDensity z)) z ^ 2) = 10 := by
  rw [lintegral_congr_ae deriv_sqrt_noise_ae, lintegral_indicator measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => antideriv2 x)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  · exact Filter.Eventually.of_forall fun z => by positivity

end WeightedSpectralSketch.LowerBound.TVLAux

namespace WeightedSpectralSketch.LowerBound.TVLAux

open FoundationsRL.DECLower

instance noiseProd_isProb (E : Type*) [Fintype E] : IsProbabilityMeasure (noiseProd E) := by
  unfold noiseProd; infer_instance

theorem hellinger2_noise_shift (h : ℝ) :
    hellinger2 (noiseLaw.map (· + h)) noiseLaw ≤ ENNReal.ofReal (5 * h ^ 2) := by
  have hfin : ∫⁻ z, ENNReal.ofReal (deriv (fun z => Real.sqrt (noiseDensity z)) z ^ 2) < ⊤ := by
    rw [lintegral_deriv_sqrt_noise]; exact ENNReal.ofNat_lt_top
  have key := hellinger_shift noiseDensity noiseDensity_nonneg noiseDensity_measurable
    noise_lintegral (fun a b => sqrt_noise_ac a b) hfin h
  rw [lintegral_deriv_sqrt_noise] at key
  have hc : hellinger2 (noiseLaw.map (· + h)) noiseLaw =
      hellinger2 noiseLaw (noiseLaw.map (· + h)) := by
    unfold hellinger2; rw [hellingerSq_comm]
  rw [hc]
  refine le_trans key (le_of_eq ?_)
  rw [show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem hellinger2_pi_le {E : Type*} [Fintype E] (P Q : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (P e)] [∀ e, IsProbabilityMeasure (Q e)] :
    hellinger2 (Measure.pi P) (Measure.pi Q) ≤ ∑ e, hellinger2 (P e) (Q e) := by
  classical
  let eqv := Fintype.equivFin E
  have hP := (measurePreserving_piCongrLeft (α := fun _ : E => ℝ) P eqv.symm).map_eq
  have hQ := (measurePreserving_piCongrLeft (α := fun _ : E => ℝ) Q eqv.symm).map_eq
  rw [← hP, ← hQ]
  unfold hellinger2
  rw [hellingerSq_map_equiv]
  have := hellinger_tensorization (α := fun _ : Fin (Fintype.card E) => ℝ)
    (fun i => P (eqv.symm i)) (fun i => Q (eqv.symm i))
  unfold hellinger2 at this
  refine this.trans (le_of_eq ?_)
  exact Equiv.sum_comp eqv.symm (fun e => hellingerSq (P e) (Q e) / 2)

theorem sum_dext {E : Type*} [Fintype E] [DecidableEq E] (q : E) (d : {e : E // e ≠ q} → ℝ)
    (f : E → ℝ) :
    ∑ e, (if h : e = q then 0 else d ⟨e, h⟩) * f e = ∑ e : {e : E // e ≠ q}, d e * f e.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => e ≠ q)]
  have h2 : ∑ e : {e : E // ¬ e ≠ q}, (if h : e.1 = q then 0 else d ⟨e.1, h⟩) * f e.1 = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [dif_pos (not_not.1 e.2), zero_mul]
  rw [h2, add_zero]
  apply Finset.sum_congr rfl
  intro e _
  rw [dif_neg e.2]

theorem measurable_mulVec_lin {E : Type*} [Fintype E] {N : ℕ} (A : Matrix (Fin N) E ℝ)
    (w s : E → ℝ) : Measurable fun z : E → ℝ => A *ᵥ (fun e => w e * z e + s e) := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finset_sum _ fun j _ => by fun_prop

theorem tv_sq_le_of_rep {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ}
    (A : Matrix (Fin N) E ℝ) (w : E → ℝ) (q : E) (d : {e : E // e ≠ q} → ℝ)
    (hd : ∑ e, d e • (w e.1 • Aᵀ e.1) = Aᵀ q) :
    ENNReal.ofReal (tvDist (sketchLaw A w (Pi.single q 1)) (sketchLaw A w 0) ^ 2) ≤
      ENNReal.ofReal (10 * ∑ e, d e ^ 2) := by
  set D : E → ℝ := fun e => if h : e = q then 0 else d ⟨e, h⟩ with hD
  set g : (E → ℝ) → (Fin N → ℝ) := fun z => A *ᵥ (fun e => w e * z e + (0 : E → ℝ) e) with hgdef
  have hg : Measurable g := measurable_mulVec_lin A w 0
  have hshift : Measurable (fun (z : E → ℝ) e => z e + D e) := by fun_prop
  have hcol : A *ᵥ Pi.single q 1 = A *ᵥ (fun e => w e * D e) := by
    funext i
    rw [Matrix.mulVec_single_one]
    show A i q = _
    rw [show A i q = Aᵀ q i from rfl, ← hd]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have := sum_dext q d (fun e => A i e * w e)
    rw [show (∑ e, A i e * (w e * D e)) = ∑ e, D e * (A i e * w e) by
      apply Finset.sum_congr rfl; intro e _; ring, hD, this]
    apply Finset.sum_congr rfl; intro e _; simp only [transpose_apply]; ring
  have hyes : sketchLaw A w (Pi.single q 1) =
      ((noiseProd E).map (fun z e => z e + D e)).map g := by
    rw [Measure.map_map hg hshift]
    unfold sketchLaw
    congr 1
    funext z
    simp only [Function.comp, hgdef, Pi.zero_apply, add_zero]
    have e1 : (fun e => w e * z e + (Pi.single q (1 : ℝ) : E → ℝ) e) =
        (fun e => w e * z e) + (Pi.single q (1 : ℝ) : E → ℝ) := rfl
    have e2 : (fun e => w e * (z e + D e)) = (fun e => w e * z e) + (fun e => w e * D e) := by
      funext e; simp only [Pi.add_apply]; ring
    rw [e1, e2, Matrix.mulVec_add, Matrix.mulVec_add, hcol]
  have hno : sketchLaw A w 0 = (noiseProd E).map g := rfl
  have hpi : (noiseProd E).map (fun z e => z e + D e) =
      Measure.pi (fun e => noiseLaw.map (· + D e)) := by
    unfold noiseProd
    exact Measure.pi_map_pi (fun e => (measurable_add_const (D e)).aemeasurable)
  haveI : ∀ e, IsProbabilityMeasure (noiseLaw.map (· + D e)) := fun e =>
    Measure.isProbabilityMeasure_map (measurable_add_const (D e)).aemeasurable
  rw [hyes, hno, hpi]
  have hnp : noiseProd E = Measure.pi (fun _ : E => noiseLaw) := rfl
  have tvle := tvDist_map_le (Measure.pi fun e => noiseLaw.map (· + D e)) (noiseProd E) hg
  have hFR := (sq_tvDist_le_hellingerSq_le_klDiv (Measure.pi fun e => noiseLaw.map (· + D e))
    (noiseProd E)).1
  have hten := hellinger2_pi_le (fun e => noiseLaw.map (· + D e)) (fun _ => noiseLaw)
  rw [← hnp] at hten
  haveI := Measure.isProbabilityMeasure_map (μ := Measure.pi fun e => noiseLaw.map (· + D e))
    hg.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := noiseProd E) hg.aemeasurable
  have h0 := tvDist_nonneg' ((Measure.pi fun e => noiseLaw.map (· + D e)).map g)
    ((noiseProd E).map g)
  have hS : hellingerSq (Measure.pi fun e => noiseLaw.map (· + D e)) (noiseProd E) =
      2 * hellinger2 (Measure.pi fun e => noiseLaw.map (· + D e)) (noiseProd E) := by
    unfold hellinger2
    rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hsumD : ∑ e, D e ^ 2 = ∑ e, d e ^ 2 := by
    have := sum_dext q d D
    rw [show (∑ e, D e ^ 2) = ∑ e, D e * D e by
      apply Finset.sum_congr rfl; intro e _; ring, hD, this]
    apply Finset.sum_congr rfl; intro e _
    show d e * (if h : e.1 = q then 0 else d ⟨e.1, h⟩) = d e ^ 2
    rw [dif_neg e.2]; ring
  calc ENNReal.ofReal (tvDist ((Measure.pi fun e => noiseLaw.map (· + D e)).map g)
          ((noiseProd E).map g) ^ 2)
      ≤ ENNReal.ofReal (tvDist (Measure.pi fun e => noiseLaw.map (· + D e)) (noiseProd E) ^ 2) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 tvle 2)
    _ ≤ hellingerSq (Measure.pi fun e => noiseLaw.map (· + D e)) (noiseProd E) := hFR
    _ = 2 * hellinger2 (Measure.pi fun e => noiseLaw.map (· + D e)) (noiseProd E) := hS
    _ ≤ 2 * ∑ e, ENNReal.ofReal (5 * D e ^ 2) := by
        gcongr
        exact hten.trans (Finset.sum_le_sum fun e _ => hellinger2_noise_shift (D e))
    _ = ENNReal.ofReal (10 * ∑ e, d e ^ 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => by positivity),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          ← Finset.mul_sum, ← hsumD]
        congr 1; ring

end WeightedSpectralSketch.LowerBound.TVLAux

open WeightedSpectralSketch.LowerBound WeightedSpectralSketch.LowerBound.TVLAux in
theorem solution {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ}
    (A : Matrix (Fin N) E ℝ) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (q : E) :
    FoundationsRL.DECLower.tvDist (sketchLaw A w (Pi.single q 1)) (sketchLaw A w 0) ≤
      Real.sqrt
        (min 1 (10 * lev (fun e : {e : E // e ≠ q} => w e.1 • Aᵀ e.1) (Aᵀ q))).toReal := by
  haveI h1 : IsProbabilityMeasure (sketchLaw A w (Pi.single q 1)) :=
    Measure.isProbabilityMeasure_map (measurable_mulVec_lin A w _).aemeasurable
  haveI h2 : IsProbabilityMeasure (sketchLaw A w 0) :=
    Measure.isProbabilityMeasure_map (measurable_mulVec_lin A w _).aemeasurable
  set T := FoundationsRL.DECLower.tvDist (sketchLaw A w (Pi.single q 1)) (sketchLaw A w 0)
  set L := lev (fun e : {e : E // e ≠ q} => w e.1 • Aᵀ e.1) (Aᵀ q)
  have hT0 : 0 ≤ T := tvDist_nonneg' _ _
  have hT1 : T ≤ 1 := tvDist_le_one' _ _
  have hdiv : ENNReal.ofReal (T ^ 2) / 10 ≤ L := by
    refine le_iInf₂ fun c hc => ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
    refine (tv_sq_le_of_rep A w q c hc).trans (le_of_eq ?_)
    rw [show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hlev : ENNReal.ofReal (T ^ 2) ≤ 10 * L := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)] at hdiv
    rwa [mul_comm] at hdiv
  have hmin : ENNReal.ofReal (T ^ 2) ≤ min 1 (10 * L) :=
    le_min (by rw [ENNReal.ofReal_le_one]; nlinarith) hlev
  have hfin : min 1 (10 * L) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hsq : T ^ 2 ≤ (min 1 (10 * L)).toReal := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hmin
  calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq hT0).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq
