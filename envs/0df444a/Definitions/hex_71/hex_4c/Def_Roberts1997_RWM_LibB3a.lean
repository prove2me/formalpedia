-- Prove2me | Definitions.hex_71.hex_4c.Def_Roberts1997_RWM_LibB3a
-- name    : Roberts1997_RWM_LibB3a
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:15:07.997997+00:00
-- url     : https://prove2.me/theorems/714c9ffe-7f85-5d60-8446-ed8a3725c276
-- title:
--   Library: one-step analysis of the RWM move (part 1)
-- statement:
--   Part of the proved analytic core of Theorem 1.1 of Roberts–Gelman–Gilks (1997): the one-step analysis of the random walk Metropolis move from a state $x\in\mathbb R^n$. Writing the log acceptance ratio as $\Lambda=\Delta_1+W$, with $\Delta_1$ the first-coordinate contribution and $W=G+m+Q+\mathrm{Rem}$ where $G=\sigma_n\sum_{i\ge2}L'(x_i)\xi_i\sim N(0,l^2R_n)$, $m=-l^2S_n/2$, $Q$ a centred quadratic term and $\mathrm{Rem}$ the Taylor remainder, this unit proves explicit pointwise bounds on the one-step mean and variance of the first-coordinate increment in terms of $|R_n-I|$, $|S_n-I|$ and the remainder size. These bounds feed the $L^1(\pi_n)$ convergence of the drift and variance characteristics.
--
--   **Formalization Note** Helpers are in `Roberts1997.RWM.B3`.
-- source:
--   Roberts, Gelman, Gilks (1997), Ann. Appl. Probab. 7(1) 110-120, https://doi.org/10.1214/aoap/1034625254, Section 2 (proof of Theorem 1.1); Ethier-Kurtz (1986) Ch. 7 Thm 4.1

import Definitions.hex_58.hex_7e.Def_Roberts1997_RWM_LibB1
import Definitions.hex_eb.hex_46.Def_Roberts1997_RWM_LibB2


namespace Roberts1997.RWM.B3

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

noncomputable abbrev gam (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 1

lemma first_measurable (n : ℕ) : Measurable (fun x : Fin n → ℝ => first x) := by
  unfold first
  by_cases h : 0 < n
  · simp only [h, dif_pos]; exact measurable_pi_apply _
  · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const

lemma first_add_smul {n : ℕ} (x y : Fin n → ℝ) (c : ℝ) :
    first (x + c • y) = first x + c * first y := by
  unfold first; split_ifs <;> simp

lemma targetDens_measurable (hf : IsRegularTarget f) (n : ℕ) :
    Measurable (targetDens f n) := by
  unfold targetDens
  exact Finset.measurable_prod _ (fun i _ => (f_continuous hf).measurable.comp
    (measurable_pi_apply i))

lemma targetDens_pos (hf : IsRegularTarget f) {n : ℕ} (x : Fin n → ℝ) :
    0 < targetDens f n x :=
  Finset.prod_pos (fun i _ => hf.pos _)

lemma accept_mem (hf : IsRegularTarget f) {n : ℕ} (x y : Fin n → ℝ) :
    0 ≤ accept f n x y ∧ accept f n x y ≤ 1 := by
  unfold accept
  exact ⟨le_min zero_le_one (div_nonneg (targetDens_pos hf y).le (targetDens_pos hf x).le),
    min_le_left _ _⟩

lemma accept_measurable (hf : IsRegularTarget f) (n : ℕ) (s : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => accept f n p.1 (p.1 + s • p.2)) := by
  unfold accept
  refine Measurable.min measurable_const (Measurable.div ?_ ?_)
  · exact (targetDens_measurable hf n).comp (measurable_fst.add (measurable_snd.const_smul s))
  · exact (targetDens_measurable hf n).comp measurable_fst

lemma accept_eq_gmin (hf : IsRegularTarget f) {n : ℕ} (x ξ : Fin n → ℝ) (s : ℝ) :
    accept f n x (x + s • ξ) =
      gmin (∑ i, (Real.log (f (x i + s * ξ i)) - Real.log (f (x i)))) := by
  unfold accept gmin targetDens
  congr 1
  rw [Real.exp_sum]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Real.exp_sub, Real.exp_log (hf.pos _), Real.exp_log (hf.pos _)]
  simp

lemma first_step_sub (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (x : Fin n → ℝ)
    (e : (Fin n → ℝ) × unitInterval) :
    first (step f n l x e) - first x =
      if ((e.2 : ℝ)) < accept f n x (x + Real.sqrt (sigmaSq n l) • e.1)
      then Real.sqrt (sigmaSq n l) * first e.1 else 0 := by
  unfold step
  split_ifs
  · rw [first_add_smul]; ring
  · ring

lemma stepDiff_measurable (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × ((Fin n → ℝ) × unitInterval) =>
      first (step f n l p.1 p.2) - first p.1) := by
  simp_rw [first_step_sub]
  refine Measurable.ite ?_ ?_ measurable_const
  · refine measurableSet_lt (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)) ?_
    exact (accept_measurable hf n _).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  · exact ((first_measurable n).comp (measurable_fst.comp measurable_snd)).const_mul _

lemma unit_integral_ite (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ u : unitInterval, (if (u : ℝ) < a then b else 0) = b * a := by
  have hset : {u : unitInterval | (u : ℝ) < a} = Set.Iio ⟨a, ha, ha1⟩ := by
    ext u; simp [← Subtype.coe_lt_coe]
  have : (fun u : unitInterval => if (u : ℝ) < a then b else 0) =
      Set.indicator {u : unitInterval | (u : ℝ) < a} (fun _ => b) := by
    ext u; simp [Set.indicator]
  rw [this, integral_indicator_const, hset]
  · simp [Measure.real, unitInterval.volume_Iio, ENNReal.toReal_ofReal ha, mul_comm]
  · rw [hset]; exact measurableSet_Iio

lemma integrable_abs_first_pow (n : ℕ) (k : ℕ) :
    Integrable (fun ξ : Fin n → ℝ => |first ξ| ^ k) (gam n) := by
  by_cases h : 0 < n
  · have hm := measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) ⟨0, h⟩
    have hk := gauss_abs_moments.2.2.2.2 k
    have := hm.integrable_comp_of_integrable hk
    simp only [first, h, dif_pos]
    exact this
  · simp [first, h]

lemma integral_first_sq {n : ℕ} (h : 0 < n) :
    ∫ ξ, first ξ ^ 2 ∂(gam n) = 1 := by
  have hm := measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) ⟨0, h⟩
  have := integral_map (μ := gam n) hm.measurable.aemeasurable
    (f := fun z : ℝ => z ^ 2) (by fun_prop)
  rw [hm.map_eq] at this
  simp only [first, h, dif_pos]
  rw [← this]
  exact gauss_abs_moments.2.1

lemma integral_first {n : ℕ} :
    ∫ ξ, first ξ ∂(gam n) = 0 := by
  by_cases h : 0 < n
  · have hm := measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) ⟨0, h⟩
    have := integral_map (μ := gam n) hm.measurable.aemeasurable
      (f := fun z : ℝ => z) (by fun_prop)
    rw [hm.map_eq] at this
    simp only [first, h, dif_pos]
    rw [← this]
    exact integral_id_gaussianReal
  · simp [first, h]

lemma integrable_first (n : ℕ) : Integrable (fun ξ : Fin n → ℝ => first ξ) (gam n) := by
  have := integrable_abs_first_pow n 1
  simp only [pow_one] at this
  exact this.mono' (first_measurable n).aestronglyMeasurable (ae_of_all _ fun _ => by simp)

lemma integrable_first_sq (n : ℕ) : Integrable (fun ξ : Fin n → ℝ => first ξ ^ 2) (gam n) := by
  have := integrable_abs_first_pow n 2
  refine this.congr (ae_of_all _ fun _ => ?_)
  simp [sq_abs]

lemma stepMean_eq (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    stepMean f n l x = ∫ ξ, Real.sqrt (sigmaSq n l) * first ξ *
      accept f n x (x + Real.sqrt (sigmaSq n l) • ξ) ∂(gam n) := by
  unfold stepMean innovLaw
  have hmeas : Measurable (fun e : (Fin n → ℝ) × unitInterval => first (step f n l x e) - first x) :=
    (stepDiff_measurable hf n l).comp (measurable_const.prodMk measurable_id)
  rw [integral_prod]
  · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [first_step_sub]
    have hm := accept_mem hf x (x + Real.sqrt (sigmaSq n l) • ξ)
    rw [unit_integral_ite _ _ hm.1 hm.2]
  · refine Integrable.mono' (((integrable_abs_first_pow n 1).comp_fst
      (volume : Measure unitInterval)).const_mul (Real.sqrt (sigmaSq n l)))
      hmeas.aestronglyMeasurable (ae_of_all _ fun e => ?_)
    rw [first_step_sub]
    split_ifs
    · simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), pow_one, le_refl]
    · simp only [norm_zero]; positivity

lemma stepSq_eq (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    stepSq f n l x = ∫ ξ, Real.sqrt (sigmaSq n l) ^ 2 * first ξ ^ 2 *
      accept f n x (x + Real.sqrt (sigmaSq n l) • ξ) ∂(gam n) := by
  unfold stepSq innovLaw
  have hmeas : Measurable (fun e : (Fin n → ℝ) × unitInterval =>
      (first (step f n l x e) - first x) ^ 2) :=
    ((stepDiff_measurable hf n l).comp (measurable_const.prodMk measurable_id)).pow_const 2
  rw [integral_prod]
  · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [first_step_sub]
    have hm := accept_mem hf x (x + Real.sqrt (sigmaSq n l) • ξ)
    rw [← unit_integral_ite _ _ hm.1 hm.2]
    congr 1; ext u; split_ifs <;> ring
  · refine Integrable.mono' (((integrable_abs_first_pow n 2).comp_fst
      (volume : Measure unitInterval)).const_mul (Real.sqrt (sigmaSq n l) ^ 2))
      hmeas.aestronglyMeasurable (ae_of_all _ fun e => ?_)
    rw [first_step_sub]
    split_ifs
    · simp [mul_pow, sq_abs]
    · simp only [norm_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]; positivity

end Roberts1997.RWM.B3


namespace Roberts1997.RWM.B3

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

lemma gmin_continuous : Continuous gmin := continuous_const.min Real.continuous_exp

lemma gmin_measurable : Measurable gmin := gmin_continuous.measurable

lemma abs_gmin_le (y : ℝ) : |gmin y| ≤ 1 := by
  have := gmin_mem y; rw [abs_le]; constructor <;> linarith

lemma integrable_gmin_comp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) : Integrable (fun w => gmin (Y w)) P :=
  (integrable_const (1 : ℝ)).mono' (gmin_measurable.comp hY).aestronglyMeasurable
    (ae_of_all _ fun w => by simpa using abs_gmin_le (Y w))

lemma gder_measurable : Measurable gder := by
  unfold gder
  exact Measurable.ite measurableSet_Iio Real.continuous_exp.measurable measurable_const

lemma abs_gder_le (y : ℝ) : |gder y| ≤ 1 := by
  unfold gder; split_ifs with h
  · rw [abs_of_pos (Real.exp_pos y)]; exact Real.exp_le_one_iff.2 h.le
  · simp

lemma integrable_gder_comp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) : Integrable (fun w => gder (Y w)) P :=
  (integrable_const (1 : ℝ)).mono' (gder_measurable.comp hY).aestronglyMeasurable
    (ae_of_all _ fun w => by simpa using abs_gder_le (Y w))

lemma integral_gder_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) :
    ∫ w, gder (Y w) ∂P = ∫ w, gmin (Y w) ∂P - P.real {w | 0 ≤ Y w} := by
  have hs : MeasurableSet {w | 0 ≤ Y w} := measurableSet_le measurable_const hY
  have : (fun w => gder (Y w)) = fun w => gmin (Y w) - Set.indicator {w | 0 ≤ Y w} (fun _ => (1:ℝ)) w := by
    ext w; rw [gder_eq]; simp [Set.indicator]
  rw [this, integral_sub (integrable_gmin_comp P hY) ((integrable_const _).indicator hs),
    integral_indicator_const _ hs]
  simp

lemma gen_gauss_approx {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y G : Ω → ℝ} (hY : Measurable Y) (hG : Measurable G) (μ v : ℝ) (hv : 0 < v)
    (hlaw : P.map G = gaussianReal μ v.toNNReal) (hint : Integrable (fun w => Y w - G w) P)
    (e : ℝ) (he : ∫ w, |Y w - G w| ∂P ≤ e) :
    |∫ w, gmin (Y w) ∂P - ∫ y, gmin y ∂(gaussianReal μ v.toNNReal)| ≤ e ∧
    ∀ δ : ℝ, 0 < δ →
      |P.real {w | 0 ≤ Y w} - Phi (μ / Real.sqrt v)| ≤ 2 * δ / Real.sqrt v + e / δ := by
  constructor
  · rw [← hlaw, integral_map hG.aemeasurable gmin_continuous.aestronglyMeasurable,
      ← integral_sub (integrable_gmin_comp P hY) (integrable_gmin_comp P hG)]
    refine (abs_integral_le_integral_abs).trans (le_trans ?_ he)
    refine integral_mono ((integrable_gmin_comp P hY).sub (integrable_gmin_comp P hG)).abs
      hint.abs (fun w => ?_)
    exact gmin_lip _ _
  · intro δ hδ
    have hPhi : P.real {w | 0 ≤ G w} = Phi (μ / Real.sqrt v) := by
      rw [← gauss_nonneg_prob μ v hv, ← hlaw, map_measureReal_apply hG measurableSet_Ici]
      rfl
    set Bad : Set Ω := {w | |G w| ≤ δ} ∪ {w | δ ≤ |Y w - G w|}
    have hA : {w | 0 ≤ Y w} ⊆ {w | 0 ≤ G w} ∪ Bad := by
      intro w hw
      simp only [Set.mem_ofPred_eq, Set.mem_union, Bad] at hw ⊢
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2, h3⟩ := hc
      rw [abs_of_neg h1] at h2; rw [abs_lt] at h3
      linarith
    have hB : {w | 0 ≤ G w} ⊆ {w | 0 ≤ Y w} ∪ Bad := by
      intro w hw
      simp only [Set.mem_ofPred_eq, Set.mem_union, Bad] at hw ⊢
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2, h3⟩ := hc
      rw [abs_of_nonneg hw] at h2; rw [abs_lt] at h3
      linarith
    have hbad1 : P.real {w | |G w| ≤ δ} ≤ 2 * δ / Real.sqrt v := by
      have : {w | |G w| ≤ δ} = G ⁻¹' Set.Icc (-δ) δ := by ext w; simp [abs_le]
      rw [this, ← map_measureReal_apply hG measurableSet_Icc, hlaw]
      refine (gauss_anticonc μ v (-δ) δ hv).trans (le_of_eq ?_)
      congr 1; rw [max_eq_left (by linarith)]; ring
    have hbad2 : P.real {w | δ ≤ |Y w - G w|} ≤ e / δ := by
      have := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun w => abs_nonneg _)
        hint.abs δ
      rw [le_div_iff₀ hδ]; linarith
    have hbad : P.real Bad ≤ 2 * δ / Real.sqrt v + e / δ :=
      (measureReal_union_le _ _).trans (add_le_add hbad1 hbad2)
    have h1 := (measureReal_mono hA (measure_ne_top P _)).trans (measureReal_union_le _ Bad)
    have h2 := (measureReal_mono hB (measure_ne_top P _)).trans (measureReal_union_le _ Bad)
    rw [hPhi] at h1 h2
    rw [abs_le]; constructor <;> linarith

end Roberts1997.RWM.B3


namespace Roberts1997.RWM.B3

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

noncomputable abbrev Pm (m : ℕ) : Measure (ℝ × (Fin m → ℝ)) :=
  (gaussianReal 0 1).prod (gam m)

lemma Lf_continuous (hf : IsRegularTarget f) : Continuous (fun y => Real.log (f y)) :=
  (f_continuous hf).log (fun y => (hf.pos y).ne')

lemma split_integral {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ) :
    ∫ ξ, F ξ ∂(gam (m + 1)) = ∫ p, F (Fin.cons p.1 p.2) ∂(Pm m) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) 0
  rw [← h.integral_comp' (fun p : ℝ × (Fin m → ℝ) => F (Fin.cons p.1 p.2))]
  congr 1
  ext ξ
  congr 1
  exact (Fin.cons_self_tail ξ).symm

lemma sum_cons {m : ℕ} (x : Fin (m + 1) → ℝ) (s a : ℝ) (η : Fin m → ℝ) :
    ∑ i, (Real.log (f (x i + s * (Fin.cons a η : Fin (m + 1) → ℝ) i)) - Real.log (f (x i))) =
      (Real.log (f (x 0 + s * a)) - Real.log (f (x 0))) +
        ∑ j, (Real.log (f (x j.succ + s * η j)) - Real.log (f (x j.succ))) := by
  rw [Fin.sum_univ_succ]
  simp

lemma first_cons {m : ℕ} (a : ℝ) (η : Fin m → ℝ) :
    first (Fin.cons a η : Fin (m + 1) → ℝ) = a := by
  simp [first]

lemma first_eq_zero {m : ℕ} (x : Fin (m + 1) → ℝ) : first x = x 0 := by
  simp [first]

noncomputable def Wf (f : ℝ → ℝ) {m : ℕ} (s : ℝ) (y : Fin m → ℝ) (η : Fin m → ℝ) : ℝ :=
  ∑ j, (Real.log (f (y j + s * η j)) - Real.log (f (y j)))

lemma Wf_measurable (hf : IsRegularTarget f) {m : ℕ} (s : ℝ) (y : Fin m → ℝ) :
    Measurable (Wf f s y) := by
  unfold Wf
  refine Finset.measurable_sum _ (fun j _ => ?_)
  have h1 : Measurable (fun η : Fin m → ℝ => y j + s * η j) := by fun_prop
  exact ((Lf_continuous hf).measurable.comp h1).sub measurable_const

lemma stepMean_split (hf : IsRegularTarget f) (m : ℕ) (l : ℝ) (x : Fin (m + 1) → ℝ) :
    stepMean f (m + 1) l x = ∫ p, Real.sqrt (sigmaSq (m + 1) l) * p.1 *
      gmin ((Real.log (f (x 0 + Real.sqrt (sigmaSq (m + 1) l) * p.1)) - Real.log (f (x 0)))
        + Wf f (Real.sqrt (sigmaSq (m + 1) l)) (fun j => x j.succ) p.2) ∂(Pm m) := by
  rw [stepMean_eq hf, split_integral]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  rw [accept_eq_gmin hf, sum_cons, first_cons]
  rfl

lemma stepSq_split (hf : IsRegularTarget f) (m : ℕ) (l : ℝ) (x : Fin (m + 1) → ℝ) :
    stepSq f (m + 1) l x = ∫ p, Real.sqrt (sigmaSq (m + 1) l) ^ 2 * p.1 ^ 2 *
      gmin ((Real.log (f (x 0 + Real.sqrt (sigmaSq (m + 1) l) * p.1)) - Real.log (f (x 0)))
        + Wf f (Real.sqrt (sigmaSq (m + 1) l)) (fun j => x j.succ) p.2) ∂(Pm m) := by
  rw [stepSq_eq hf, split_integral]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  rw [accept_eq_gmin hf, sum_cons, first_cons]
  rfl

lemma rest_sum {m : ℕ} (g : Fin (m + 1) → ℝ) :
    ∑ i ∈ rest (m + 1), g i = ∑ j : Fin m, g j.succ := by
  unfold rest
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp

lemma cast_sub_one (m : ℕ) : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring

lemma Rn_split (m : ℕ) (x : Fin (m + 1) → ℝ) :
    Rn f (m + 1) x = (∑ j : Fin m, logD f (x j.succ) ^ 2) / m := by
  unfold Rn; rw [rest_sum (fun i => logD f (x i) ^ 2), cast_sub_one]

lemma Sn_split (m : ℕ) (x : Fin (m + 1) → ℝ) :
    Sn f (m + 1) x = -(∑ j : Fin m, logD2 f (x j.succ)) / m := by
  unfold Sn; rw [rest_sum (fun i => logD2 f (x i)), cast_sub_one]

lemma remE_split (m : ℕ) (l : ℝ) (x : Fin (m + 1) → ℝ) :
    remE f (m + 1) l x = ∑ j : Fin m, ∫ z, |Real.log (f (x j.succ + sig (m + 1) l * z))
      - Real.log (f (x j.succ)) - logD f (x j.succ) * (sig (m + 1) l * z)
      - logD2 f (x j.succ) * (sig (m + 1) l * z) ^ 2 / 2| ∂(gaussianReal 0 1) := by
  unfold remE
  rw [rest_sum (fun i => ∫ z, |Real.log (f (x i + sig (m + 1) l * z))
      - Real.log (f (x i)) - logD f (x i) * (sig (m + 1) l * z)
      - logD2 f (x i) * (sig (m + 1) l * z) ^ 2 / 2| ∂(gaussianReal 0 1))]

end Roberts1997.RWM.B3


namespace Roberts1997.RWM.B3

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

lemma integrable_abs_pow_N (k : ℕ) : Integrable (fun z : ℝ => |z| ^ k) (gaussianReal 0 1) :=
  gauss_abs_moments.2.2.2.2 k

lemma integrable_fst_abs_pow (m k : ℕ) :
    Integrable (fun p : ℝ × (Fin m → ℝ) => |p.1| ^ k) (Pm m) :=
  (integrable_abs_pow_N k).comp_fst _

lemma int_fst {m : ℕ} (g : ℝ → ℝ) : ∫ p, g p.1 ∂(Pm m) = ∫ a, g a ∂(gaussianReal 0 1) := by
  rw [integral_fun_fst]; simp

lemma integrable_fst_mul_bdd {m : ℕ} {F : ℝ × (Fin m → ℝ) → ℝ} (k : ℕ) (hF : Measurable F)
    (hb : ∀ p, |F p| ≤ 1) : Integrable (fun p => p.1 ^ k * F p) (Pm m) := by
  refine (integrable_fst_abs_pow m k).mono' ((measurable_fst.pow_const k).mul hF).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (hb p)

lemma meas_comb {m : ℕ} {D : ℝ → ℝ} (hD : Measurable D) {W : (Fin m → ℝ) → ℝ}
    (hW : Measurable W) : Measurable (fun p : ℝ × (Fin m → ℝ) => gmin (D p.1 + W p.2)) :=
  gmin_measurable.comp ((hD.comp measurable_fst).add (hW.comp measurable_snd))

lemma E_i {m : ℕ} {D : ℝ → ℝ} (hD : Measurable D) {W : (Fin m → ℝ) → ℝ} (hW : Measurable W)
    (s B : ℝ) (hB : 0 ≤ B) (hDb : ∀ a, |D a - s * a| ≤ B * a ^ 2) :
    |∫ p, p.1 * gmin (D p.1 + W p.2) ∂(Pm m) - ∫ p, p.1 * gmin (s * p.1 + W p.2) ∂(Pm m)|
      ≤ 2 * B := by
  have hs : Measurable (fun a : ℝ => s * a) := measurable_const.mul measurable_id
  have i1 := integrable_fst_mul_bdd 1 (meas_comb hD hW) (fun p => abs_gmin_le _)
  have i2 := integrable_fst_mul_bdd 1 (meas_comb hs hW) (fun p => abs_gmin_le _)
  simp only [pow_one] at i1 i2
  rw [← integral_sub i1 i2]
  refine abs_integral_le_integral_abs.trans ?_
  have i3 : Integrable (fun p : ℝ × (Fin m → ℝ) => B * |p.1| ^ 3) (Pm m) :=
    (integrable_fst_abs_pow m 3).const_mul B
  refine (integral_mono (i1.sub i2).abs i3 (fun p => ?_)).trans ?_
  · simp only [Pi.sub_apply]
    rw [← mul_sub, abs_mul]
    calc |p.1| * |gmin (D p.1 + W p.2) - gmin (s * p.1 + W p.2)|
        ≤ |p.1| * |D p.1 - s * p.1| := by
          refine mul_le_mul_of_nonneg_left ((gmin_lip _ _).trans (le_of_eq ?_)) (abs_nonneg _)
          ring_nf
      _ ≤ |p.1| * (B * p.1 ^ 2) := by gcongr; exact hDb _
      _ = B * |p.1| ^ 3 := by rw [← sq_abs p.1]; ring
  · rw [integral_const_mul, int_fst (fun a => |a| ^ 3)]
    nlinarith [gauss_abs_moments.2.2.1]

lemma E_ii {m : ℕ} {W : (Fin m → ℝ) → ℝ} (hW : Measurable W) (s : ℝ) :
    ∫ p, p.1 * gmin (s * p.1 + W p.2) ∂(Pm m) = s * ∫ p, gder (s * p.1 + W p.2) ∂(Pm m) := by
  have hs : Measurable (fun a : ℝ => s * a) := measurable_const.mul measurable_id
  have i1 := integrable_fst_mul_bdd 1 (meas_comb hs hW) (fun p => abs_gmin_le _)
  simp only [pow_one] at i1
  have hY : Measurable (fun p : ℝ × (Fin m → ℝ) => s * p.1 + W p.2) :=
    (hs.comp measurable_fst).add (hW.comp measurable_snd)
  rw [integral_prod_symm _ i1, integral_prod_symm _ (integrable_gder_comp _ hY),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  exact stein_gmin s (W η)

lemma E_iii {m : ℕ} {W : (Fin m → ℝ) → ℝ} :
    ∫ p, p.1 ^ 2 * gmin (W p.2) ∂(Pm m) = ∫ η, gmin (W η) ∂(gam m) := by
  rw [integral_prod_mul (fun a : ℝ => a ^ 2) (fun η => gmin (W η)), gauss_abs_moments.2.1, one_mul]

lemma E_iv {m : ℕ} {D : ℝ → ℝ} (hD : Measurable D) {W : (Fin m → ℝ) → ℝ} (hW : Measurable W)
    (s B : ℝ) (hB : 0 ≤ B) (hDb : ∀ a, |D a| ≤ |s| * |a| + B * a ^ 2) :
    |∫ p, p.1 ^ 2 * gmin (D p.1 + W p.2) ∂(Pm m) - ∫ p, p.1 ^ 2 * gmin (W p.2) ∂(Pm m)|
      ≤ 2 * |s| + 3 * B := by
  have i1 := integrable_fst_mul_bdd 2 (meas_comb hD hW) (fun p => abs_gmin_le _)
  have i2 : Integrable (fun p : ℝ × (Fin m → ℝ) => p.1 ^ 2 * gmin (W p.2)) (Pm m) :=
    integrable_fst_mul_bdd 2 (gmin_measurable.comp (hW.comp measurable_snd))
      (fun p => abs_gmin_le _)
  rw [← integral_sub i1 i2]
  refine abs_integral_le_integral_abs.trans ?_
  have i3 : Integrable (fun p : ℝ × (Fin m → ℝ) => |s| * |p.1| ^ 3 + B * |p.1| ^ 4) (Pm m) :=
    ((integrable_fst_abs_pow m 3).const_mul _).add ((integrable_fst_abs_pow m 4).const_mul _)
  refine (integral_mono (i1.sub i2).abs i3 (fun p => ?_)).trans ?_
  · simp only [Pi.sub_apply]
    rw [← mul_sub, abs_mul]
    calc |p.1 ^ 2| * |gmin (D p.1 + W p.2) - gmin (W p.2)|
        ≤ |p.1 ^ 2| * |D p.1| := by
          refine mul_le_mul_of_nonneg_left ((gmin_lip _ _).trans (le_of_eq ?_)) (abs_nonneg _)
          ring_nf
      _ ≤ |p.1 ^ 2| * (|s| * |p.1| + B * p.1 ^ 2) := by gcongr; exact hDb _
      _ = |s| * |p.1| ^ 3 + B * |p.1| ^ 4 := by
          rw [abs_pow, ← sq_abs p.1]; ring
  · rw [integral_add ((integrable_fst_abs_pow m 3).const_mul _)
      ((integrable_fst_abs_pow m 4).const_mul _), integral_const_mul, integral_const_mul,
      int_fst (fun a => |a| ^ 3), int_fst (fun a => |a| ^ 4)]
    have h4 : ∫ a, |a| ^ 4 ∂(gaussianReal 0 1) = 3 := by
      rw [← gauss_abs_moments.2.2.2.1]; congr 1; ext a
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [h4]
    nlinarith [gauss_abs_moments.2.2.1, abs_nonneg s]

lemma G_law (m : ℕ) (mu : ℝ) (c : Fin m → ℝ) :
    Measure.map (fun η : Fin m → ℝ => mu + ∑ j, c j * η j) (gam m) =
      gaussianReal mu (∑ j, c j ^ 2).toNNReal := by
  have h1 := gauss_lincomb m c
  have hm : Measurable (fun η : Fin m → ℝ => ∑ j, c j * η j) := by fun_prop
  have : (fun η : Fin m → ℝ => mu + ∑ j, c j * η j) = (fun z => mu + z) ∘
      (fun η : Fin m → ℝ => ∑ j, c j * η j) := rfl
  rw [this, ← Measure.map_map (by fun_prop) hm, h1, gaussianReal_map_const_add]
  simp

end Roberts1997.RWM.B3


namespace Roberts1997.RWM.B3

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

noncomputable def rem2 (f : ℝ → ℝ) (y h : ℝ) : ℝ :=
  Real.log (f (y + h)) - Real.log (f y) - logD f y * h - logD2 f y * h ^ 2 / 2

noncomputable def Gf (f : ℝ → ℝ) {m : ℕ} (s : ℝ) (y : Fin m → ℝ) (η : Fin m → ℝ) : ℝ :=
  (∑ j, s ^ 2 * logD2 f (y j) / 2) + ∑ j, s * logD f (y j) * η j

lemma rem2_continuous (hf : IsRegularTarget f) (y s : ℝ) :
    Continuous (fun z => rem2 f y (s * z)) := by
  unfold rem2
  have h1 : Continuous (fun z : ℝ => Real.log (f (y + s * z))) :=
    (Lf_continuous hf).comp (by fun_prop)
  fun_prop

lemma integrable_rem2 (hf : IsRegularTarget f) (y s : ℝ) :
    Integrable (fun z => rem2 f y (s * z)) (gaussianReal 0 1) := by
  obtain ⟨K, hK0, hK⟩ := taylor2 hf
  refine ((integrable_abs_pow_N 2).const_mul (K * s ^ 2)).mono'
    (rem2_continuous hf y s).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (hK y (s * z)).trans (le_of_eq ?_)
  rw [sq_abs]; ring

lemma int_eval {m : ℕ} (j : Fin m) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ η, g (η j) ∂(gam m) = ∫ z, g z ∂(gaussianReal 0 1) := by
  have hm := measurePreserving_eval (μ := fun _ : Fin m => gaussianReal 0 1) j
  have := integral_map (μ := gam m) hm.measurable.aemeasurable (f := g)
    hg.aestronglyMeasurable
  rw [hm.map_eq] at this
  exact this.symm

lemma integrable_eval {m : ℕ} (j : Fin m) {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 1)) :
    Integrable (fun η : Fin m → ℝ => g (η j)) (gam m) :=
  (measurePreserving_eval (μ := fun _ : Fin m => gaussianReal 0 1) j).integrable_comp_of_integrable hg

lemma W_sub_G {m : ℕ} (s : ℝ) (y η : Fin m → ℝ) :
    Wf f s y η - Gf f s y η = (∑ j, rem2 f (y j) (s * η j)) +
      ∑ j, (s ^ 2 * logD2 f (y j) / 2) * (η j ^ 2 - 1) := by
  unfold Wf Gf
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold rem2; ring

lemma WG_bound (hf : IsRegularTarget f) {m : ℕ} (s : ℝ) (y : Fin m → ℝ) :
    Integrable (fun η => Wf f s y η - Gf f s y η) (gam m) ∧
    ∫ η, |Wf f s y η - Gf f s y η| ∂(gam m) ≤
      (∑ j, ∫ z, |rem2 f (y j) (s * z)| ∂(gaussianReal 0 1)) +
        Real.sqrt (2 * ∑ j, (s ^ 2 * logD2 f (y j) / 2) ^ 2) := by
  have iA : ∀ j : Fin m, Integrable (fun η : Fin m → ℝ => rem2 f (y j) (s * η j)) (gam m) :=
    fun j => integrable_eval j (integrable_rem2 hf (y j) s)
  have hA : Integrable (fun η : Fin m → ℝ => ∑ j, rem2 f (y j) (s * η j)) (gam m) :=
    integrable_finsetSum _ (fun j _ => iA j)
  have hQ := gauss_chi_dev m (fun j => s ^ 2 * logD2 f (y j) / 2)
  simp_rw [W_sub_G]
  refine ⟨hA.add hQ.1, ?_⟩
  calc ∫ η, |(∑ j, rem2 f (y j) (s * η j)) + ∑ j, (s ^ 2 * logD2 f (y j) / 2) * (η j ^ 2 - 1)|
        ∂(gam m)
      ≤ ∫ η, ((∑ j, |rem2 f (y j) (s * η j)|) +
          |∑ j, (s ^ 2 * logD2 f (y j) / 2) * (η j ^ 2 - 1)|) ∂(gam m) := by
        refine integral_mono (hA.add hQ.1).abs
          ((integrable_finsetSum _ (fun j _ => (iA j).abs)).add hQ.1.abs) (fun η => ?_)
        exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    _ = (∑ j, ∫ z, |rem2 f (y j) (s * z)| ∂(gaussianReal 0 1)) +
          ∫ η, |∑ j, (s ^ 2 * logD2 f (y j) / 2) * (η j ^ 2 - 1)| ∂(gam m) := by
        rw [integral_add (integrable_finsetSum _ (fun j _ => (iA j).abs)) hQ.1.abs,
          integral_finsetSum _ (fun j _ => (iA j).abs)]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        exact int_eval j (g := fun z => |rem2 f (y j) (s * z)|)
          (rem2_continuous hf (y j) s).abs.measurable
    _ ≤ _ := add_le_add le_rfl hQ.2

end Roberts1997.RWM.B3


