-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.transition_minorization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:35:31.813276+00:00
-- url     : https://prove2.me/submissions/df2d0f5e-c8d1-4135-bd88-6be73017f58f

import Mathlib
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
import Theorems.hex_3c.hex_ae.Thm_GPhNGIDiffusion_OccupationCLT_brownian_past_indep_future
import Theorems.hex_b7.hex_09.Thm_EthierKurtz_exists_isStandardBrownian
import Theorems.hex_ea.hex_7d.Thm_EthierKurtz_IsStandardBrownian_shift
import Theorems.hex_49.hex_93.Thm_GPhNGIDiffusion_EMError_additiveSDE_flow_exists
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model

open MeasureTheory Set

namespace A3

/-- Integral form of Grönwall's inequality. -/
lemma gronwall_int (y A : ℝ → ℝ) (hy : Continuous y) (hA : Continuous A) (L : ℝ) (hL : 0 ≤ L)
    (s : ℝ) (hs : 0 ≤ s) (hA0 : ∀ t ∈ Icc 0 s, 0 ≤ A t)
    (h : ∀ t ∈ Icc 0 s, y t ≤ A t + L * ∫ u in (0 : ℝ)..t, y u) :
    ∫ u in (0 : ℝ)..s, y u ≤ Real.exp (L * s) * ∫ u in (0 : ℝ)..s, A u := by
  set F : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, y u with hFdef
  set G : ℝ → ℝ := fun t => Real.exp (-(L * t)) * F t with hGdef
  have hF : ∀ t, HasDerivAt F (y t) t := fun t => (hy.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hG : ∀ t, HasDerivAt G (Real.exp (-(L * t)) * (y t - L * F t)) t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.exp (-(L * t))) (Real.exp (-(L * t)) * (-L)) t := by
      have h0 := ((hasDerivAt_id' t).const_mul L).neg
      rw [mul_one] at h0
      exact h0.exp
    exact (h1.mul (hF t)).congr_deriv (by ring)
  have hGcont : Continuous fun t => Real.exp (-(L * t)) * (y t - L * F t) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun t _ => hG t) (hGcont.intervalIntegrable _ _)
  have hG0 : G 0 = 0 := by simp [hGdef, hFdef]
  have hmono : ∫ t in (0 : ℝ)..s, Real.exp (-(L * t)) * (y t - L * F t)
      ≤ ∫ t in (0 : ℝ)..s, A t := by
    apply intervalIntegral.integral_mono_on hs (hGcont.intervalIntegrable _ _)
      (hA.intervalIntegrable _ _)
    intro t ht
    have h1 := h t ht
    have he : Real.exp (-(L * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hepos := Real.exp_pos (-(L * t))
    have hA' := hA0 t ht
    calc Real.exp (-(L * t)) * (y t - L * F t) ≤ Real.exp (-(L * t)) * A t :=
          mul_le_mul_of_nonneg_left (by simp only [hFdef]; linarith) hepos.le
      _ ≤ A t := by nlinarith
  rw [hint, hG0, sub_zero] at hmono
  have hFs : F s = Real.exp (L * s) * G s := by
    simp only [hGdef]; rw [← mul_assoc, ← Real.exp_add]; simp
  change F s ≤ _
  rw [hFs]
  exact mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le

/-- Jensen's inequality for time integrals. -/
lemma pow_integral_le (A : ℝ → ℝ) (hA : Continuous A) (s : ℝ) (hs : 0 ≤ s)
    (hA0 : ∀ t ∈ Icc 0 s, 0 ≤ A t) (n : ℕ) :
    (∫ u in (0 : ℝ)..s, A u) ^ (n + 1) ≤ s ^ n * ∫ u in (0 : ℝ)..s, A u ^ (n + 1) := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0; simp
  have hJ := (convexOn_pow (n + 1)).map_set_average_le (μ := volume) (t := Ioc 0 s) (f := A)
    ((continuous_pow (n + 1)).continuousOn) isClosed_Ici (by simp [hpos]) (by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hA0 t ⟨ht.1.le, ht.2⟩)
    ((hA.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (((hA.pow (n + 1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  simp only [setAverage_eq, smul_eq_mul,
    Real.volume_real_Ioc, sub_zero, max_eq_left hpos.le] at hJ
  rw [← intervalIntegral.integral_of_le hs, ← intervalIntegral.integral_of_le hs] at hJ
  set I := ∫ u in (0 : ℝ)..s, A u
  set J := ∫ u in (0 : ℝ)..s, A u ^ (n + 1)
  rw [mul_pow, inv_pow] at hJ
  have hsn : 0 < s ^ (n + 1) := by positivity
  have := mul_le_mul_of_nonneg_left hJ hsn.le
  rw [← mul_assoc, mul_inv_cancel₀ hsn.ne', one_mul] at this
  calc I ^ (n + 1) ≤ s ^ (n + 1) * (s⁻¹ * J) := this
    _ = s ^ n * J := by field_simp; ring

end A3


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MarkovX

/-- Freezing lemma: if `ξ` is `mF`-measurable, `mF ⊥ mG`, and `f` is `Borel ⊗ mG`-measurable, then
`E f(ξ, ·) = ∫ (E f(y, ·)) law(ξ)(dy)`. -/
lemma freeze {Ω E : Type*} (mF mG : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [mE : MeasurableSpace E] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (hF : mF ≤ mΩ) (hG : mG ≤ mΩ) (hind : Indep mF mG Pr)
    (ξ : Ω → E) (hξ : Measurable[mF] ξ) (f : E × Ω → ℝ≥0∞)
    (hf : @Measurable (E × Ω) ℝ≥0∞ (@Prod.instMeasurableSpace E Ω mE mG) _ f) :
    ∫⁻ ω, f (ξ ω, ω) ∂Pr = ∫⁻ y, ∫⁻ ω, f (y, ω) ∂Pr ∂(Pr.map ξ) := by
  have hξm : Measurable ξ := hξ.mono hF le_rfl
  have hid : @Measurable Ω Ω mΩ mG id := fun s hs => hG s hs
  let PG : @Measure Ω mG := @Measure.map Ω Ω mΩ mG id Pr
  have hPG : ∀ s, MeasurableSet[mG] s → PG s = Pr s := by
    intro s hs
    show (@Measure.map Ω Ω mΩ mG id Pr) s = Pr s
    rw [Measure.map_apply (μ := Pr) hid hs]; rfl
  have : @IsProbabilityMeasure Ω mG PG := ⟨by rw [hPG _ MeasurableSet.univ]; exact measure_univ⟩
  have hI : @IndepFun Ω E Ω mΩ mE mG ξ id Pr := by
    refine (IndepFun_iff_Indep (mβ := mE) (mγ := mG) ξ id Pr).2 ?_
    have h1 : MeasurableSpace.comap ξ mE ≤ mF := hξ.comap_le
    have h2 : MeasurableSpace.comap (id : Ω → Ω) mG = mG := MeasurableSpace.comap_id
    rw [h2]
    exact indep_of_indep_of_le_left hind h1
  have hmap := (@indepFun_iff_map_prod_eq_prod_map_map Ω E Ω mΩ Pr ξ id mE mG _
    hξm.aemeasurable (@Measurable.aemeasurable Ω Ω mΩ mG id Pr hid)).1 hI
  have hpair : @Measurable Ω (E × Ω) mΩ (@Prod.instMeasurableSpace E Ω mE mG)
      (fun ω => (ξ ω, id ω)) := hξm.prodMk hid
  calc ∫⁻ ω, f (ξ ω, ω) ∂Pr
      = @lintegral (E × Ω) (@Prod.instMeasurableSpace E Ω mE mG)
          (@Measure.map Ω (E × Ω) mΩ (@Prod.instMeasurableSpace E Ω mE mG)
            (fun ω => (ξ ω, id ω)) Pr) f := by
        rw [@lintegral_map Ω (E × Ω) mΩ (@Prod.instMeasurableSpace E Ω mE mG) Pr f _ hf hpair]
        rfl
    _ = @lintegral (E × Ω) (@Prod.instMeasurableSpace E Ω mE mG)
          (@Measure.prod E Ω mE mG (Pr.map ξ) PG) f := by rw [hmap]
    _ = ∫⁻ y, @lintegral Ω mG PG (fun ω => f (y, ω)) ∂(Pr.map ξ) :=
        @lintegral_prod E Ω mE mG (Pr.map ξ) PG _ f hf.aemeasurable
    _ = ∫⁻ y, ∫⁻ ω, f (y, ω) ∂Pr ∂(Pr.map ξ) := by
        congr 1; funext y
        have hfy : @Measurable Ω ℝ≥0∞ mG _ (fun ω => f (y, ω)) :=
          hf.comp (@measurable_prodMk_left E Ω mE mG y)
        show @lintegral Ω mG (@Measure.map Ω Ω mΩ mG id Pr) (fun ω => f (y, ω)) = _
        rw [@lintegral_map Ω Ω mΩ mG Pr _ id hfy hid]
        rfl

end MarkovX


open MeasureTheory Set
open scoped NNReal

namespace MarkovX

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma flow_lip (b : E → E) (K : ℝ≥0) (hb : LipschitzWith K b) (c : ℝ≥0 → E)
    (X Y : ℝ≥0 → E) (hX : Continuous X) (hY : Continuous Y) (x y : E)
    (hXe : ∀ t : ℝ≥0, X t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal)) + c t)
    (hYe : ∀ t : ℝ≥0, Y t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (Y s.toNNReal)) + c t)
    (t : ℝ≥0) :
    ‖X t - Y t‖ ≤ ‖x - y‖ * (1 + K * t * Real.exp (K * t)) := by
  have hbc : Continuous b := hb.continuous
  have hXr : Continuous fun r : ℝ => X r.toNNReal := hX.comp continuous_real_toNNReal
  have hYr : Continuous fun r : ℝ => Y r.toNNReal := hY.comp continuous_real_toNNReal
  set u : ℝ → ℝ := fun r => ‖X r.toNNReal - Y r.toNNReal‖ with hu
  have huc : Continuous u := (hXr.sub hYr).norm
  have hbound : ∀ r : ℝ, 0 ≤ r → u r ≤ ‖x - y‖ + (K : ℝ) * ∫ s in (0 : ℝ)..r, u s := by
    intro r hr
    have e : X r.toNNReal - Y r.toNNReal = (x - y) + ∫ s in (0 : ℝ)..r,
        (b (X s.toNNReal) - b (Y s.toNNReal)) := by
      have hi := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := r)
        (f := fun s => b (X s.toNNReal)) (g := fun s => b (Y s.toNNReal))
        ((hbc.comp hXr).intervalIntegrable 0 r) ((hbc.comp hYr).intervalIntegrable 0 r)
      rw [hXe, hYe, hi]
      simp only [Real.coe_toNNReal _ hr]
      abel
    simp only [hu]
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    refine (intervalIntegral.norm_integral_le_integral_norm hr).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr
      (((hbc.comp hXr).sub (hbc.comp hYr)).norm.intervalIntegrable 0 r)
      ((continuous_const.mul huc).intervalIntegrable 0 r) fun s _ => ?_
    exact hb.norm_sub_le _ _
  have hK : (0 : ℝ) ≤ K := K.2
  have ht : (0 : ℝ) ≤ t := t.2
  have hg := A3.gronwall_int u (fun _ => ‖x - y‖) huc continuous_const K hK t ht
    (fun _ _ => norm_nonneg _) (fun r hr => hbound r hr.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hg
  have h1 := hbound t ht
  have h2 := mul_le_mul_of_nonneg_left hg hK
  have hu_t : u t = ‖X t - Y t‖ := by simp [hu]
  rw [← hu_t]
  have hxy := norm_nonneg (x - y)
  nlinarith [Real.exp_pos (K * t)]

lemma flow_unique (b : E → E) (K : ℝ≥0) (hb : LipschitzWith K b) (c : ℝ≥0 → E)
    (X Y : ℝ≥0 → E) (hX : Continuous X) (hY : Continuous Y) (x : E)
    (hXe : ∀ t : ℝ≥0, X t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal)) + c t)
    (hYe : ∀ t : ℝ≥0, Y t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (Y s.toNNReal)) + c t) :
    X = Y := by
  funext t
  have := flow_lip b K hb c X Y hX hY x x hXe hYe t
  rw [sub_self, norm_zero, zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end MarkovX


open MeasureTheory Set
open scoped NNReal

namespace MarkovX
open GPhNGIDiffusion.EMError

variable {d : ℕ}

lemma mv_sub' (A : Matrix (Fin d) (Fin d) ℝ) (u v : EthierKurtz.SDEState d) :
    mv A (u - v) = mv A u - mv A v := by
  unfold mv
  rw [WithLp.ofLp_sub, Matrix.mulVec_sub, WithLp.toLp_sub]

lemma shift_eq {Ω : Type*} (b : EthierKurtz.SDEState d → EthierKurtz.SDEState d)
    (hbc : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ)
    (B X : ℝ≥0 → Ω → EthierKurtz.SDEState d) (x : EthierKurtz.SDEState d)
    (hX : SolvesAdditiveSDE b σ B X x) (s : ℝ≥0) (ω : Ω) (u : ℝ≥0) :
    X (s + u) ω = X s ω + (∫ r in (0 : ℝ)..(u : ℝ), b (X (s + r.toNNReal) ω)) +
      mv σ (B (s + u) ω - B s ω) := by
  have hXr : Continuous fun r : ℝ => b (X r.toNNReal ω) :=
    hbc.comp ((hX.1 ω).comp continuous_real_toNNReal)
  rw [hX.2 ω (s + u), hX.2 ω s, mv_sub']
  have h1 : ∫ r in (0 : ℝ)..(u : ℝ), b (X (s + r.toNNReal) ω) =
      ∫ r in (0 : ℝ)..(u : ℝ), b (X ((s : ℝ) + r).toNNReal ω) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hu0 : (0 : ℝ) ≤ u := u.2
    have hr0 : 0 ≤ r := by
      rcases Set.mem_uIcc.1 hr with h | h
      · exact h.1
      · linarith [h.1, h.2]
    have e : s + r.toNNReal = ((s : ℝ) + r).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal _ hr0]
      exact (Real.coe_toNNReal _ (add_nonneg s.2 hr0)).symm
    rw [e]
  have h2 : ∫ r in (0 : ℝ)..(u : ℝ), b (X ((s : ℝ) + r).toNNReal ω) =
      ∫ r in (s : ℝ)..((s : ℝ) + u), b (X r.toNNReal ω) := by
    rw [intervalIntegral.integral_comp_add_left (fun r => b (X r.toNNReal ω)), add_zero]
  have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := (s : ℝ))
    (c := (s : ℝ) + u) (hXr.intervalIntegrable _ _) (hXr.intervalIntegrable _ _)
  rw [h1, h2, NNReal.coe_add, ← h3]
  abel

end MarkovX


open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MarkovX
open GPhNGIDiffusion.EMError

variable {d : ℕ}

/-- joint measurability of a flow that is Lipschitz in the start point -/
lemma flow_meas {Ω : Type*} (m : MeasurableSpace Ω) (b : EthierKurtz.SDEState d → EthierKurtz.SDEState d)
    (K : ℝ≥0) (hb : LipschitzWith K b) (σ : Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → EthierKurtz.SDEState d) (X : EthierKurtz.SDEState d → ℝ≥0 → Ω → EthierKurtz.SDEState d)
    (hX : ∀ x, SolvesAdditiveSDE b σ B (X x) x) (t : ℝ≥0) (hm : ∀ x, Measurable[m] (X x t)) :
    @Measurable (EthierKurtz.SDEState d × Ω) (EthierKurtz.SDEState d)
      (@Prod.instMeasurableSpace _ _ _ m) _ (fun p => X p.1 t p.2) := by
  have hc : ∀ ω, Continuous fun x => X x t ω := by
    intro ω
    refine (LipschitzWith.of_dist_le_mul (f := fun x => X x t ω)
      (K := (1 + K * t * Real.exp (K * t)).toNNReal) fun x y => ?_).continuous
    have := flow_lip b K hb (fun u => mv σ (B u ω)) (fun u => X x u ω) (fun u => X y u ω)
      ((hX x).1 ω) ((hX y).1 ω) x y (fun u => (hX x).2 ω u) (fun u => (hX y).2 ω u) t
    rw [dist_eq_norm, dist_eq_norm]
    have hK : (0 : ℝ) ≤ 1 + K * t * Real.exp (K * t) := by positivity
    rw [Real.coe_toNNReal _ (by positivity)]
    nlinarith [norm_nonneg (x - y), norm_nonneg (X x t ω - X y t ω)]
  exact @measurable_uncurry_of_continuous_of_measurable Ω (EthierKurtz.SDEState d) _ _ _ _ _ _ _ _
    _ _ m (fun x ω => X x t ω) hc hm

/-- the setup: a Brownian motion and a solution flow -/
lemma law_eq (b : EthierKurtz.SDEState d → EthierKurtz.SDEState d) (σ : Matrix (Fin d) (Fin d) ℝ)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction b σ P) {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (B : ℝ≥0 → Ω → EthierKurtz.SDEState d)
    (hB : EthierKurtz.IsStandardBrownian Pr B)
    (X : EthierKurtz.SDEState d → ℝ≥0 → Ω → EthierKurtz.SDEState d)
    (hX : ∀ x, SolvesAdditiveSDE b σ B (X x) x) (t : ℝ≥0) (x : EthierKurtz.SDEState d) :
    P t x = Pr.map (X x t) := (hP Ω Pr B (X x) x hB (hX x) t).symm

/-- the natural past `σ(B_r : r ≤ s)` -/
def pastSA {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → EthierKurtz.SDEState d) (s : ℝ≥0) :
    MeasurableSpace Ω :=
  ⨆ r : Set.Iic s, MeasurableSpace.comap (B r.1) inferInstance

/-- the future increments `σ(B_{s+u} − B_s : u ≥ 0)` -/
def futSA {Ω : Type*} (B : ℝ≥0 → Ω → EthierKurtz.SDEState d) (s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (p : ℝ≥0 × Fin d) => B (s + p.1) ω p.2 - B s ω p.2) inferInstance

end MarkovX



open MeasureTheory Measure Set
open scoped NNReal ENNReal

namespace MinorX

variable {d : ℕ}

lemma vol_image_le (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0)
    (hF : LipschitzWith K F) (S : Set (EuclideanSpace ℝ (Fin d))) :
    volume (F '' S) ≤ (K : ℝ≥0∞) ^ d * volume S := by
  have e := isAddLeftInvariant_eq_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d)))
  set c := addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d)))
  have h := hF.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d) S
  rw [ENNReal.rpow_natCast] at h
  rw [e, Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  calc (c : ℝ≥0∞) * μH[(d : ℝ)] (F '' S) ≤ c * ((K : ℝ≥0∞) ^ d * μH[(d : ℝ)] S) := by gcongr
    _ = (K : ℝ≥0∞) ^ d * (c * μH[(d : ℝ)] S) := by ring

end MinorX


open MeasureTheory Set Metric
open scoped NNReal ENNReal

namespace MinorX

variable {d : ℕ}


section
variable (A Ai : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) (hAi : ∀ v, Ai (A v) = v) (hA : ∀ w, A (Ai w) = w)
  (h : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) (ε : ℝ≥0) (hh : LipschitzWith ε h) (hsmall : ‖Ai‖ * ε ≤ 1 / 2)

include hAi hh hsmall in
lemma inv_lip (v v' : (EuclideanSpace ℝ (Fin d))) : ‖v - v'‖ ≤ 2 * ‖Ai‖ * ‖(A v + h v) - (A v' + h v')‖ := by
  have e : v - v' = Ai ((A v + h v) - (A v' + h v') - (h v - h v')) := by
    rw [show (A v + h v) - (A v' + h v') - (h v - h v') = A (v - v') by rw [map_sub]; abel, hAi]
  have h1 : ‖v - v'‖ ≤ ‖Ai‖ * (‖(A v + h v) - (A v' + h v')‖ + ε * ‖v - v'‖) := by
    conv_lhs => rw [e]
    refine (Ai.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_sub_le _ _).trans (add_le_add_right (hh.norm_sub_le _ _) _)
  have hn := norm_nonneg Ai
  have h2 : ‖Ai‖ * (ε * ‖v - v'‖) ≤ 1 / 2 * ‖v - v'‖ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  nlinarith [norm_nonneg (v - v'), norm_nonneg ((A v + h v) - (A v' + h v'))]

include hA hh hsmall in
lemma inv_exists (w : (EuclideanSpace ℝ (Fin d))) : ∃ v, A v + h v = w := by
  set Φ : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) := fun v => Ai (w - h v)
  have hΦ : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun v v' => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have : Φ v - Φ v' = Ai (h v' - h v) := by
      simp only [Φ]; rw [← map_sub]; congr 1; abel
    rw [this]
    refine (Ai.le_opNorm _).trans ?_
    have h1 := hh.norm_sub_le v' v
    rw [norm_sub_rev v' v] at h1
    have hn := norm_nonneg Ai
    calc ‖Ai‖ * ‖h v' - h v‖ ≤ ‖Ai‖ * (ε * ‖v - v'‖) := mul_le_mul_of_nonneg_left h1 hn
      _ = (‖Ai‖ * ε) * ‖v - v'‖ := by ring
      _ ≤ 1 / 2 * ‖v - v'‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖v - v'‖ := by norm_num
  refine ⟨ContractingWith.fixedPoint Φ hΦ, ?_⟩
  have hfix := ContractingWith.fixedPoint_isFixedPt (f := Φ) hΦ
  set v := ContractingWith.fixedPoint Φ hΦ
  have : A v = w - h v := by
    conv_lhs => rw [← hfix]
    exact hA _
  rw [this]; abel

include hAi hA hh hsmall in
/-- the image of a ball under `A + h` covers the unit ball -/
lemma inv_ball (w : (EuclideanSpace ℝ (Fin d))) (hw : ‖w‖ ≤ 1) :
    ∃ v, A v + h v = w ∧ ‖v‖ ≤ 2 * ‖Ai‖ * (1 + ‖A 0 + h 0‖) := by
  obtain ⟨v, hv⟩ := inv_exists A Ai hA h ε hh hsmall w
  refine ⟨v, hv, ?_⟩
  have := inv_lip A Ai hAi h ε hh hsmall v 0
  rw [sub_zero, hv] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (norm_sub_le _ _).trans (by linarith)

include hAi hA hh hsmall in
lemma vol_preimage (S : Set (EuclideanSpace ℝ (Fin d))) :
    volume (S ∩ closedBall 0 1) ≤ ((‖A‖₊ + ε : ℝ≥0) : ℝ≥0∞) ^ d *
      volume ((fun v => A v + h v) ⁻¹' S ∩ closedBall 0 (2 * ‖Ai‖ * (1 + ‖A 0 + h 0‖))) := by
  have hF : LipschitzWith (‖A‖₊ + ε) (fun v => A v + h v) := A.lipschitz.add hh
  refine le_trans (measure_mono ?_) (vol_image_le _ _ hF _)
  intro w ⟨hwS, hw⟩
  rw [mem_closedBall_zero_iff] at hw
  obtain ⟨v, hv, hvn⟩ := inv_ball A Ai hAi hA h ε hh hsmall w hw
  exact ⟨v, ⟨by simp only [mem_preimage, hv]; exact hwS, mem_closedBall_zero_iff.2 hvn⟩, hv⟩

end

end MinorX


open MeasureTheory Set
open scoped NNReal

namespace MinorX

lemma gron_simple (u : ℝ → ℝ) (huc : Continuous u) (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (t : ℝ) (ht : 0 ≤ t) (h : ∀ r ∈ Icc 0 t, u r ≤ a + K * ∫ s in (0 : ℝ)..r, u s) :
    u t ≤ a * (1 + K * t * Real.exp (K * t)) := by
  have hg := A3.gronwall_int u (fun _ => a) huc continuous_const K hK t ht (fun _ _ => ha) h
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hg
  have h1 := h t ⟨ht, le_rfl⟩
  have h2 := mul_le_mul_of_nonneg_left hg hK
  nlinarith [Real.exp_pos (K * t)]

lemma growth_mono (K : ℝ) (hK : 0 ≤ K) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    1 + K * r * Real.exp (K * r) ≤ 1 + K * t * Real.exp (K * t) := by
  have h1 : Real.exp (K * r) ≤ Real.exp (K * t) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : K * r ≤ K * t := by nlinarith
  have := mul_le_mul h2 h1 (Real.exp_pos _).le (by nlinarith)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma flow_lip2 (b : E → E) (K : ℝ≥0) (hb : LipschitzWith K b) (c1 c2 : ℝ≥0 → E)
    (X Y : ℝ≥0 → E) (hX : Continuous X) (hY : Continuous Y) (x y : E)
    (hXe : ∀ t : ℝ≥0, X t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal)) + c1 t)
    (hYe : ∀ t : ℝ≥0, Y t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (Y s.toNNReal)) + c2 t)
    (t : ℝ≥0) (a : ℝ) (ha : ∀ r : ℝ≥0, r ≤ t → ‖x - y‖ + ‖c1 r - c2 r‖ ≤ a) :
    ‖X t - Y t‖ ≤ a * (1 + K * t * Real.exp (K * t)) := by
  have hbc : Continuous b := hb.continuous
  have hXr : Continuous fun r : ℝ => X r.toNNReal := hX.comp continuous_real_toNNReal
  have hYr : Continuous fun r : ℝ => Y r.toNNReal := hY.comp continuous_real_toNNReal
  set u : ℝ → ℝ := fun r => ‖X r.toNNReal - Y r.toNNReal‖ with hu
  have huc : Continuous u := (hXr.sub hYr).norm
  have ha0 : 0 ≤ a := le_trans (by positivity) (ha 0 (zero_le))
  have hbound : ∀ r ∈ Icc (0 : ℝ) t, u r ≤ a + (K : ℝ) * ∫ s in (0 : ℝ)..r, u s := by
    intro r ⟨hr, hrt⟩
    have e : X r.toNNReal - Y r.toNNReal = ((x - y) + (c1 r.toNNReal - c2 r.toNNReal)) +
        ∫ s in (0 : ℝ)..r, (b (X s.toNNReal) - b (Y s.toNNReal)) := by
      have hi := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := r)
        (f := fun s => b (X s.toNNReal)) (g := fun s => b (Y s.toNNReal))
        ((hbc.comp hXr).intervalIntegrable 0 r) ((hbc.comp hYr).intervalIntegrable 0 r)
      rw [hXe, hYe, hi]
      simp only [Real.coe_toNNReal _ hr]
      abel
    simp only [hu]
    rw [e]
    have hrt' : r.toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]; exact hrt
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (ha _ hrt')) ?_)
    refine (intervalIntegral.norm_integral_le_integral_norm hr).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr
      (((hbc.comp hXr).sub (hbc.comp hYr)).norm.intervalIntegrable 0 r)
      ((continuous_const.mul huc).intervalIntegrable 0 r) fun s _ => ?_
    exact hb.norm_sub_le _ _
  have := gron_simple u huc a K ha0 K.2 t t.2 hbound
  simpa [hu] using this

lemma flow_norm (b : E → E) (K : ℝ≥0) (hb : LipschitzWith K b) (c : ℝ≥0 → E)
    (X : ℝ≥0 → E) (hX : Continuous X) (x : E)
    (hXe : ∀ t : ℝ≥0, X t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal)) + c t)
    (t : ℝ≥0) (a : ℝ) (ha : ∀ r : ℝ≥0, r ≤ t → ‖x‖ + t * ‖b 0‖ + ‖c r‖ ≤ a) :
    ‖X t‖ ≤ a * (1 + K * t * Real.exp (K * t)) := by
  have hbc : Continuous b := hb.continuous
  have hXr : Continuous fun r : ℝ => X r.toNNReal := hX.comp continuous_real_toNNReal
  set u : ℝ → ℝ := fun r => ‖X r.toNNReal‖ with hu
  have huc : Continuous u := hXr.norm
  have ha0 : 0 ≤ a := le_trans (by positivity) (ha 0 (zero_le))
  have hbound : ∀ r ∈ Icc (0 : ℝ) t, u r ≤ a + (K : ℝ) * ∫ s in (0 : ℝ)..r, u s := by
    intro r ⟨hr, hrt⟩
    have hrt' : r.toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]; exact hrt
    simp only [hu]
    rw [hXe, Real.coe_toNNReal _ hr]
    have hI : ‖∫ s in (0 : ℝ)..r, b (X s.toNNReal)‖ ≤ r * ‖b 0‖ + K * ∫ s in (0 : ℝ)..r, u s := by
      refine (intervalIntegral.norm_integral_le_integral_norm hr).trans ?_
      have : ∫ s in (0 : ℝ)..r, (‖b 0‖ + K * u s) = r * ‖b 0‖ + K * ∫ s in (0 : ℝ)..r, u s := by
        have hi := intervalIntegral.integral_add (μ := volume) (a := 0) (b := r)
          (f := fun _ => ‖b 0‖) (g := fun s => (K : ℝ) * u s) intervalIntegrable_const
          ((continuous_const.mul huc).intervalIntegrable 0 r)
        rw [hi, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
          sub_zero]
      rw [← this]
      refine intervalIntegral.integral_mono_on hr ((hbc.comp hXr).norm.intervalIntegrable 0 r)
        ((continuous_const.add (continuous_const.mul huc)).intervalIntegrable 0 r) fun s _ => ?_
      have := hb.norm_sub_le (X s.toNNReal) 0
      rw [sub_zero] at this
      have h2 := norm_sub_norm_le (b (X s.toNNReal)) (b 0)
      simp only [hu]
      linarith
    have h3 := ha _ hrt'
    have h4 : r * ‖b 0‖ ≤ t * ‖b 0‖ := mul_le_mul_of_nonneg_right hrt (norm_nonneg _)
    calc ‖(x + ∫ s in (0 : ℝ)..r, b (X s.toNNReal)) + c r.toNNReal‖
        ≤ ‖x‖ + ‖∫ s in (0 : ℝ)..r, b (X s.toNNReal)‖ + ‖c r.toNNReal‖ := norm_add₃_le
      _ ≤ a + K * ∫ s in (0 : ℝ)..r, u s := by linarith
  have := gron_simple u huc a K ha0 K.2 t t.2 hbound
  simpa [hu] using this

end MinorX


open MeasureTheory Set
open scoped NNReal

namespace MinorX

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma h_lip (b : E → E) (K : ℝ≥0) (hb : LipschitzWith K b) (L : E →L[ℝ] E) (ψ : ℝ≥0 → ℝ)
    (hψ : ∀ r, |ψ r| ≤ 1) (T : ℝ≥0) (hψT : ψ T = 1) (w : ℝ≥0 → E) (x : E)
    (Y : E → ℝ≥0 → E) (hY : ∀ v, Continuous (Y v))
    (hYe : ∀ v (t : ℝ≥0), Y v t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (Y v s.toNNReal)) +
      (L (ψ t • v) + w t))
    (v v' : E) :
    ‖(Y v T - L v) - (Y v' T - L v')‖ ≤
      K * T * (‖L‖ * (1 + K * T * Real.exp (K * T))) * ‖v - v'‖ := by
  have hbc : Continuous b := hb.continuous
  have hYr : ∀ v, Continuous fun r : ℝ => Y v r.toNNReal := fun v =>
    (hY v).comp continuous_real_toNNReal
  have hT : (0 : ℝ) ≤ T := T.2
  set G := 1 + K * T * Real.exp (K * T)
  -- pointwise difference of the flows
  have hpt : ∀ r : ℝ≥0, r ≤ T → ‖Y v r - Y v' r‖ ≤ ‖L‖ * ‖v - v'‖ * G := by
    intro r hr
    have := flow_lip2 b K hb (fun t => L (ψ t • v) + w t) (fun t => L (ψ t • v') + w t)
      (Y v) (Y v') (hY v) (hY v') x x (hYe v) (hYe v') r (‖L‖ * ‖v - v'‖) (fun q _ => by
        rw [sub_self, norm_zero, zero_add, add_sub_add_right_eq_sub, ← map_sub, ← smul_sub]
        refine (L.le_opNorm _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg L)
        have := mul_le_mul_of_nonneg_right (hψ q) (norm_nonneg (v - v'))
        linarith)
    refine this.trans (mul_le_mul_of_nonneg_left (growth_mono K K.2 r.2 hr) (by positivity))
  have e : (Y v T - L v) - (Y v' T - L v') =
      ∫ s in (0 : ℝ)..T, (b (Y v s.toNNReal) - b (Y v' s.toNNReal)) := by
    have hi := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := (T : ℝ))
      (f := fun s => b (Y v s.toNNReal)) (g := fun s => b (Y v' s.toNNReal))
      ((hbc.comp (hYr v)).intervalIntegrable 0 T) ((hbc.comp (hYr v')).intervalIntegrable 0 T)
    rw [hi, hYe v T, hYe v' T, hψT, one_smul, one_smul]
    abel
  rw [e]
  refine (intervalIntegral.norm_integral_le_integral_norm hT).trans ?_
  have hb2 : ∀ s ∈ Icc (0 : ℝ) T, ‖b (Y v s.toNNReal) - b (Y v' s.toNNReal)‖ ≤
      K * (‖L‖ * ‖v - v'‖ * G) := by
    intro s ⟨hs, hsT⟩
    refine (hb.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (hpt _ ?_) K.2)
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs]; exact hsT
  calc ∫ s in (0 : ℝ)..T, ‖b (Y v s.toNNReal) - b (Y v' s.toNNReal)‖
      ≤ ∫ s in (0 : ℝ)..T, (K : ℝ) * (‖L‖ * ‖v - v'‖ * G) :=
        intervalIntegral.integral_mono_on hT
          (((hbc.comp (hYr v)).sub (hbc.comp (hYr v'))).norm.intervalIntegrable 0 T)
          intervalIntegrable_const hb2
    _ = K * T * (‖L‖ * G) * ‖v - v'‖ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

end MinorX


open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MinorX

lemma bridge_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (T : ℝ≥0) (ψ : ℝ≥0 → ℝ) (hψ : ∀ s, ψ s * T = min s T) :
    IndepFun (B T) (fun ω s => B s ω - ψ s * B T ω) P := by
  have mX t := hB.aemeasurable t
  have := hB.isGaussianProcess.isProbabilityMeasure
  have h := IsGaussianProcess.indepFun_of_covariance_eq_zero (P := P)
    (X := fun (_ : Unit) ω => B T ω) (Y := fun s ω => B s ω - ψ s * B T ω) ?_ ?_ ?_ ?_
  · have h2 := h.comp (φ := fun f : Unit → ℝ => f ()) (ψ := id) (measurable_pi_apply (X := fun _ : Unit => ℝ) ())
      measurable_id
    exact h2
  · apply hB.isGaussianProcess.of_isGaussianProcess
    rintro (u | s)
    · exact ⟨{T},
        { toFun x := x ⟨T, by simp⟩
          map_add' x y := by simp
          map_smul' c x := by simp }, by simp⟩
    · exact ⟨{s, T},
        { toFun x := x ⟨s, by simp⟩ - ψ s * x ⟨T, by simp⟩
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring }, by simp⟩
  · intro _; exact mX T
  · intro s; exact (mX s).sub ((mX T).const_mul _)
  · intro _ s
    have hm : ∀ t, MemLp (B t) 2 P := fun t =>
      (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    rw [covariance_fun_sub_right (hm T) (hm s) ((hm T).const_mul _),
      covariance_const_mul_right, hB.covariance_eval, hB.covariance_eval, min_self, min_comm]
    rw [← hψ s]; ring

end MinorX


open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MinorX

variable {d : ℕ}

/-- the (endpoint, bridge) split of a scalar path -/
def bmap (T : ℝ≥0) (ψ : ℝ≥0 → ℝ) (w : ℝ≥0 → ℝ) : ℝ × (ℝ≥0 → ℝ) :=
  (w T, fun s => w s - ψ s * w T)

lemma bmap_meas (T : ℝ≥0) (ψ : ℝ≥0 → ℝ) : Measurable (bmap T ψ) := by
  unfold bmap
  refine (measurable_pi_apply T).prodMk (measurable_pi_lambda _ fun s => ?_)
  exact (measurable_pi_apply s).sub ((measurable_pi_apply T).const_mul _)

lemma joint_law {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EthierKurtz.SDEState d) (hB : EthierKurtz.IsStandardBrownian Pr B)
    (T : ℝ≥0) (ψ : ℝ≥0 → ℝ) (hψ : ∀ s, ψ s * T = min s T) :
    Pr.map (fun ω => ((fun i => B T ω i), (fun i s => B s ω i - ψ s * B T ω i))) =
      (Pr.map fun ω i => B T ω i).prod (Pr.map fun ω i s => B s ω i - ψ s * B T ω i) := by
  have hBc : ∀ (u : ℝ≥0) (i : Fin d), Measurable fun ω => B u ω i := fun u i =>
    (EuclideanSpace.proj i).continuous.measurable.comp (hB.1 u)
  have hpath : ∀ i, Measurable fun ω (t : ℝ≥0) => B t ω i := fun i =>
    measurable_pi_lambda _ fun t => hBc t i
  have hind : iIndepFun (fun i ω t => B t ω i) Pr := hB.2.2.2
  set pr : Fin d → Ω → ℝ × (ℝ≥0 → ℝ) := fun i ω => bmap T ψ (fun t => B t ω i) with hpr
  have hprm : ∀ i, Measurable (pr i) := fun i => (bmap_meas T ψ).comp (hpath i)
  have hpairs : iIndepFun pr Pr := hind.comp (fun _ => bmap T ψ) (fun _ => bmap_meas T ψ)
  have h3 := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hprm i).aemeasurable)).1 hpairs
  have h4 : ∀ i, Pr.map (pr i) = (Pr.map fun ω => B T ω i).prod
      (Pr.map fun ω s => B s ω i - ψ s * B T ω i) := by
    intro i
    have hI := bridge_indep (hB.2.2.1 i).toIsPreBrownianReal T ψ hψ
    exact (indepFun_iff_map_prod_eq_prod_map_map (hBc T i).aemeasurable
      (measurable_pi_lambda _ fun s => (hBc s i).sub ((hBc T i).const_mul _)).aemeasurable).1 hI
  have h5 : Pr.map (fun ω i => B T ω i) = Measure.pi fun i => Pr.map fun ω => B T ω i := by
    have : iIndepFun (fun i ω => B T ω i) Pr :=
      hind.comp (fun _ w => w T) (fun _ => measurable_pi_apply T)
    exact (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hBc T i).aemeasurable)).1 this
  have h6 : Pr.map (fun ω i s => B s ω i - ψ s * B T ω i) =
      Measure.pi fun i => Pr.map fun ω s => B s ω i - ψ s * B T ω i := by
    have : iIndepFun (fun i ω s => B s ω i - ψ s * B T ω i) Pr :=
      hind.comp (fun _ w s => w s - ψ s * w T) (fun _ => measurable_pi_lambda _ fun s =>
        (measurable_pi_apply s).sub ((measurable_pi_apply T).const_mul _))
    exact (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_lambda _ fun s =>
      (hBc s i).sub ((hBc T i).const_mul _)).aemeasurable)).1 this
  have he : (fun ω => ((fun i => B T ω i), (fun i s => B s ω i - ψ s * B T ω i))) =
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ (ℝ≥0 → ℝ) (Fin d)) ∘ (fun ω i => pr i ω) := by
    funext ω; rfl
  rw [he, ← Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow ℝ (ℝ≥0 → ℝ) (Fin d)).measurable
    (measurable_pi_lambda _ hprm), h3, h5, h6]
  simp_rw [h4]
  exact (measurePreserving_arrowProdEquivProdArrow ℝ (ℝ≥0 → ℝ) (Fin d) _ _).map_eq

end MinorX


open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MinorX

variable {d : ℕ}

lemma pi_gauss_eq (T : ℝ≥0) (hT : T ≠ 0) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 T) =
      volume.withDensity (fun x : Fin d → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 T (x i))) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hint : ∀ i, Integrable (gaussianPDFReal 0 T) ((volume : Measure ℝ).restrict (s i)) :=
    fun i => (integrable_gaussianPDFReal 0 T).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => setIntegral_nonneg (hs i) fun x _ => gaussianPDFReal_nonneg _ _ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply_eq_integral _ hT]

lemma pdf_ge (T : ℝ≥0) (ρ t : ℝ) (ht : |t| ≤ ρ) :
    gaussianPDFReal 0 T ρ ≤ gaussianPDFReal 0 T t := by
  rw [gaussianPDFReal_def]
  dsimp only
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 : (t - 0) ^ 2 ≤ (ρ - 0) ^ 2 := by
    rw [sub_zero, sub_zero, ← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have h2 : (0 : ℝ) ≤ 2 * T := by positivity
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right h1 h2

lemma pi_gauss_lb (T : ℝ≥0) (hT : T ≠ 0) (ρ : ℝ) (S : Set (Fin d → ℝ)) (hS : MeasurableSet S) :
    ENNReal.ofReal (gaussianPDFReal 0 T ρ ^ d) * volume (S ∩ univ.pi fun _ => Icc (-ρ) ρ) ≤
      Measure.pi (fun _ : Fin d => gaussianReal 0 T) S := by
  rw [pi_gauss_eq T hT, withDensity_apply _ hS]
  have hC : MeasurableSet (S ∩ univ.pi fun _ : Fin d => Icc (-ρ) ρ) :=
    hS.inter (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  rw [← setLIntegral_const]
  refine le_trans (setLIntegral_mono' hC fun x hx => ?_)
    (lintegral_mono_set inter_subset_left)
  refine ENNReal.ofReal_le_ofReal ?_
  have hx2 := hx.2
  simp only [mem_pi, mem_univ, true_implies, mem_Icc] at hx2
  calc gaussianPDFReal 0 T ρ ^ d = ∏ _i : Fin d, gaussianPDFReal 0 T ρ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i, gaussianPDFReal 0 T (x i) :=
        Finset.prod_le_prod (fun _ _ => gaussianPDFReal_nonneg _ _ _)
          fun i _ => pdf_ge T ρ (x i) (abs_le.2 (hx2 i))

end MinorX


open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace MinorX

variable {d : ℕ}

lemma law_coords {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EthierKurtz.SDEState d) (hB : EthierKurtz.IsStandardBrownian Pr B)
    (T : ℝ≥0) :
    Pr.map (fun ω i => B T ω i) = Measure.pi fun _ : Fin d => gaussianReal 0 T := by
  have hBc : ∀ (u : ℝ≥0) (i : Fin d), Measurable fun ω => B u ω i := fun u i =>
    (EuclideanSpace.proj i).continuous.measurable.comp (hB.1 u)
  have hind : iIndepFun (fun i ω => B T ω i) Pr :=
    hB.2.2.2.comp (fun _ w => w T) (fun _ => measurable_pi_apply T)
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hBc T i).aemeasurable)).1 hind]
  congr 1; funext i
  exact ((hB.2.2.1 i).toIsPreBrownianReal.hasLaw_eval T).map_eq

lemma law_BT_lb {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EthierKurtz.SDEState d) (hB : EthierKurtz.IsStandardBrownian Pr B)
    (T : ℝ≥0) (hT : T ≠ 0) (ρ : ℝ) :
    ENNReal.ofReal (gaussianPDFReal 0 T ρ ^ d) •
        (volume : Measure (EthierKurtz.SDEState d)).restrict (closedBall 0 ρ) ≤ Pr.map (B T) := by
  have hBc : ∀ (u : ℝ≥0) (i : Fin d), Measurable fun ω => B u ω i := fun u i =>
    (EuclideanSpace.proj i).continuous.measurable.comp (hB.1 u)
  have hξ : Measurable fun ω (i : Fin d) => B T ω i := measurable_pi_lambda _ fun i => hBc T i
  have e : Pr.map (B T) = (Pr.map fun ω i => B T ω i).map (WithLp.toLp 2) := by
    rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable hξ]; rfl
  rw [e, law_coords Pr B hB T, Measure.le_iff]
  intro S hS
  rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable hS, Measure.smul_apply,
    Measure.restrict_apply hS, smul_eq_mul]
  refine le_trans ?_ (pi_gauss_lb T hT ρ _ ((PiLp.continuous_toLp 2 _).measurable hS))
  gcongr
  rw [← (PiLp.volume_preserving_toLp (ι := Fin d)).measure_preimage
    (hS.inter measurableSet_closedBall).nullMeasurableSet]
  refine measure_mono fun x ⟨hxS, hxB⟩ => ⟨hxS, ?_⟩
  simp only [mem_pi, mem_univ, true_implies, mem_Icc]
  intro i
  rw [mem_closedBall_zero_iff] at hxB
  have := PiLp.norm_apply_le (WithLp.toLp 2 x) i
  simp only [PiLp.toLp_apply, Real.norm_eq_abs] at this
  exact abs_le.1 (this.trans hxB)

end MinorX


open MeasureTheory Set Metric
open scoped NNReal ENNReal

namespace MinorX
open GPhNGIDiffusion.EMError

variable {d : ℕ}

/-- the matrix `σ` as a continuous linear map -/
noncomputable abbrev Lc (σ : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) σ

lemma mv_Lc (σ : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) : mv σ v = Lc σ v := rfl

lemma Lc_inv (σ : Matrix (Fin d) (Fin d) ℝ) (hσ : IsUnit σ.det) :
    (∀ v, Lc σ⁻¹ (Lc σ v) = v) ∧ ∀ w, Lc σ (Lc σ⁻¹ w) = w := by
  constructor
  · intro v
    rw [← mv_Lc, ← mv_Lc]
    unfold mv
    simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hσ]
  · intro w
    rw [← mv_Lc, ← mv_Lc]
    unfold mv
    simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hσ]

/-- the deterministic core: for a fixed noise path `z`, the time-`T` map `v ↦ Y v T` pulls the unit
ball back with a controlled volume loss -/
lemma det_core (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0)
    (hb : LipschitzWith K b) (σ : Matrix (Fin d) (Fin d) ℝ) (hσ : IsUnit σ.det)
    (T : ℝ≥0) (ψ : ℝ≥0 → ℝ) (hψ : ∀ r, |ψ r| ≤ 1) (hψT : ψ T = 1)
    (hsmall : ‖Lc σ⁻¹‖ * (K * T * (‖Lc σ‖ * (1 + K * T * Real.exp (K * T)))) ≤ 1 / 2)
    (z : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (M R : ℝ) (hz : ∀ r, r ≤ T → ‖z r‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ R)
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → EuclideanSpace ℝ (Fin d)) (hY : ∀ v, Continuous (Y v))
    (hYe : ∀ v (t : ℝ≥0), Y v t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (Y v s.toNNReal)) +
      mv σ (ψ t • v + z t))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    volume (A ∩ closedBall 0 1) ≤
      ((‖Lc σ‖₊ + (K * T * (‖Lc σ‖ * (1 + K * T * Real.exp (K * T)))).toNNReal : ℝ≥0) : ℝ≥0∞) ^ d *
        volume ((fun v => Y v T) ⁻¹' A ∩ closedBall 0
          (2 * ‖Lc σ⁻¹‖ * (1 + (R + T * ‖b 0‖ + ‖Lc σ‖ * M) * (1 + K * T * Real.exp (K * T))))) := by
  set ε : ℝ := K * T * (‖Lc σ‖ * (1 + K * T * Real.exp (K * T))) with hε
  have hε0 : 0 ≤ ε := by positivity
  set h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun v => Y v T - Lc σ v with hh
  have hYe' : ∀ v (t : ℝ≥0), Y v t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (Y v s.toNNReal)) +
      (Lc σ (ψ t • v) + Lc σ (z t)) := by
    intro v t; rw [hYe, mv_Lc, map_add]
  have hlip : LipschitzWith ε.toNNReal h := by
    refine LipschitzWith.of_dist_le_mul fun v v' => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hε0]
    exact h_lip b K hb (Lc σ) ψ hψ T hψT (fun t => Lc σ (z t)) x Y hY hYe' v v'
  have hsm : ‖Lc σ⁻¹‖ * (ε.toNNReal : ℝ) ≤ 1 / 2 := by rwa [Real.coe_toNNReal _ hε0]
  obtain ⟨hinv1, hinv2⟩ := Lc_inv σ hσ
  have hv := vol_preimage (Lc σ) (Lc σ⁻¹) hinv1 hinv2 h ε.toNNReal hlip hsm A
  have hF : (fun v => Lc σ v + h v) = fun v => Y v T := by
    funext v; simp only [hh]; abel
  rw [hF] at hv
  refine hv.trans (mul_le_mul_right (measure_mono (inter_subset_inter_right _
    (closedBall_subset_closedBall ?_))) _)
  -- the size of `Y 0 T`
  have hY0 : ‖Y 0 T‖ ≤ (R + T * ‖b 0‖ + ‖Lc σ‖ * M) * (1 + K * T * Real.exp (K * T)) := by
    refine flow_norm b K hb (fun t => Lc σ (z t)) (Y 0) (hY 0) x (fun t => ?_) T _ fun r hr => ?_
    · rw [hYe', smul_zero, map_zero, zero_add]
    · have := (Lc σ).le_opNorm (z r)
      have := mul_le_mul_of_nonneg_left (hz r hr) (norm_nonneg (Lc σ))
      linarith
  have : Lc σ 0 + h 0 = Y 0 T := by simp only [hh]; abel
  rw [this]
  have := norm_nonneg (Lc σ⁻¹)
  nlinarith

end MinorX


open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace MinorX
open GPhNGIDiffusion.EMError

variable {d : ℕ}

lemma choose_T (a l K : ℝ) (ha : 0 ≤ a) (hl : 0 ≤ l) (hK : 0 ≤ K) :
    ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ) ≤ 1 ∧
      a * (K * T * (l * (1 + K * T * Real.exp (K * T)))) ≤ 1 / 2 := by
  set c0 := a * K * l * (1 + K * Real.exp K) with hc0
  have hc0n : 0 ≤ c0 := by positivity
  refine ⟨(1 / (2 * (c0 + 1))).toNNReal, by simp; positivity, ?_, ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity), div_le_one (by positivity)]; linarith
  · set T := (1 / (2 * (c0 + 1))).toNNReal
    have hT : (T : ℝ) = 1 / (2 * (c0 + 1)) := Real.coe_toNNReal _ (by positivity)
    have hT1 : (T : ℝ) ≤ 1 := by rw [hT, div_le_one (by positivity)]; linarith
    have hT0 : (0 : ℝ) ≤ T := T.2
    have he : K * T * Real.exp (K * T) ≤ K * Real.exp K := by
      have h1 : Real.exp (K * T) ≤ Real.exp K := Real.exp_le_exp.2 (by nlinarith)
      have h2 : K * T ≤ K := by nlinarith
      exact mul_le_mul h2 h1 (Real.exp_pos _).le hK
    have h3 : a * (K * T * (l * (1 + K * T * Real.exp (K * T)))) ≤ T * c0 := by
      rw [hc0]
      have : 0 ≤ a * K * T * l := by positivity
      nlinarith
    have h4 : (T : ℝ) * c0 ≤ 1 / 2 := by
      rw [hT, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
    linarith

lemma exists_good {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hZ : ∀ ω, Continuous fun s => Z s ω) (T : ℝ≥0) :
    ∃ M : ℝ, 0 < Pr {ω | ∀ r, r ≤ T → ‖Z r ω‖ ≤ M} := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ n : ℕ, Pr {ω | ∀ r, r ≤ T → ‖Z r ω‖ ≤ n} = 0 := fun n => le_antisymm (hcon n) bot_le
  have hU : (⋃ n : ℕ, {ω | ∀ r, r ≤ T → ‖Z r ω‖ ≤ (n : ℝ)}) = univ := by
    refine eq_univ_of_forall fun ω => ?_
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      ((hZ ω).continuousOn)
    obtain ⟨n, hn⟩ := exists_nat_ge C
    exact mem_iUnion.2 ⟨n, fun r hr => ((hC r ⟨zero_le, hr⟩).trans hn)⟩
  have := measure_iUnion_null h0
  rw [hU, measure_univ] at this
  exact one_ne_zero this

/-- `Borel ⊗ m` on `ℝ^d × Ω` -/
def mYsp {Ω : Type*} (m : MeasurableSpace Ω) : MeasurableSpace (EuclideanSpace ℝ (Fin d) × Ω) :=
  @Prod.instMeasurableSpace _ _ _ m

end MinorX

open MarkovX MinorX GPhNGIDiffusion.EMError in
theorem solution {d : ℕ}
    (b : EthierKurtz.SDEState d → EthierKurtz.SDEState d) (K : ℝ≥0) (hb : LipschitzWith K b)
    (σ : Matrix (Fin d) (Fin d) ℝ) (hσ : IsUnit σ.det)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : GPhNGIDiffusion.EMError.IsTransitionFunction b σ P) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ R : ℝ, ∃ α : ℝ, 0 < α ∧ ∃ ν : Measure (EthierKurtz.SDEState d),
      IsProbabilityMeasure ν ∧ ∀ x, ‖x‖ ≤ R → ∀ A, MeasurableSet A →
        ENNReal.ofReal α * ν A ≤ P T x A := by
  obtain ⟨T, hT0, hT1, hsmall⟩ := choose_T ‖Lc σ⁻¹‖ ‖Lc σ‖ K (norm_nonneg _) (norm_nonneg _) K.2
  refine ⟨T, hT0, fun R => ?_⟩
  obtain ⟨Ω, mΩ, Pr, hPr, B, hB⟩ := EthierKurtz.exists_isStandardBrownian d
  obtain ⟨X, hX⟩ := GPhNGIDiffusion.EMError.additiveSDE_flow_exists b K hb σ B hB.2.1
  have hTne : T ≠ 0 := hT0.ne'
  have hTr : (0 : ℝ) < T := hT0
  -- the bridge decomposition
  set ψ : ℝ≥0 → ℝ := fun s => min (s : ℝ) T / T with hψdef
  have hψc : Continuous ψ := (continuous_subtype_val.min continuous_const).div_const _
  have hψ1 : ∀ r, |ψ r| ≤ 1 := by
    intro r
    rw [abs_of_nonneg (by positivity), div_le_one hTr]; exact min_le_right _ _
  have hψT : ψ T = 1 := by simp [hψdef, hTr.ne']
  have hψm : ∀ s, ψ s * T = ((min s T : ℝ≥0) : ℝ) := by
    intro s; simp only [hψdef, NNReal.coe_min]; field_simp
  set Z : ℝ≥0 → Ω → EthierKurtz.SDEState d := fun s ω => B s ω - ψ s • B T ω with hZdef
  set ζ : Ω → (Fin d → ℝ≥0 → ℝ) := fun ω i s => B s ω i - ψ s * B T ω i with hζdef
  have hZc : ∀ ω, Continuous fun s => Z s ω := fun ω =>
    (hB.2.1 ω).sub (hψc.smul continuous_const)
  have hBc : ∀ (u : ℝ≥0) (i : Fin d), Measurable fun ω => B u ω i := fun u i =>
    (EuclideanSpace.proj i).continuous.measurable.comp (hB.1 u)
  have hζm : Measurable ζ := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun s =>
    (hBc s i).sub ((hBc T i).const_mul _)
  -- independence of `B T` and the bridge
  have hjoint := joint_law Pr B hB T ψ hψm
  have hξm : Measurable fun ω (i : Fin d) => B T ω i := measurable_pi_lambda _ fun i => hBc T i
  have hIξζ : IndepFun (fun ω (i : Fin d) => B T ω i) ζ Pr :=
    (indepFun_iff_map_prod_eq_prod_map_map hξm.aemeasurable hζm.aemeasurable).2 hjoint
  have hI : IndepFun (B T) ζ Pr := by
    have := hIξζ.comp (φ := WithLp.toLp 2) (ψ := id) (PiLp.continuous_toLp 2 _).measurable
      measurable_id
    exact this
  have hind : Indep (MeasurableSpace.comap (B T) inferInstance)
      (MeasurableSpace.comap ζ inferInstance) Pr := (IndepFun_iff_Indep _ _ _).1 hI
  have hG : MeasurableSpace.comap ζ inferInstance ≤ mΩ := hζm.comap_le
  have hF : MeasurableSpace.comap (B T) inferInstance ≤ mΩ := (hB.1 T).comap_le
  -- the parametrised flow on `ℝ^d × Ω`
  set D : ℝ≥0 → EthierKurtz.SDEState d × Ω → EthierKurtz.SDEState d :=
    fun s p => ψ s • p.1 + Z s p.2 with hDdef
  have hDc : ∀ p, Continuous fun s => D s p := fun p =>
    (hψc.smul continuous_const).add (hZc p.2)
  obtain ⟨Y, hY⟩ := GPhNGIDiffusion.EMError.additiveSDE_flow_exists b K hb σ D hDc
  have hsolY : GPhNGIDiffusion.OccupationCLT.IsSolution b σ D Y :=
    fun x p => ⟨(hY x).1 p, fun t => (hY x).2 p t⟩
  have hZζ : ∀ s ω, Z s ω = WithLp.toLp 2 (fun i => ζ ω i s) := by
    intro s ω; ext i; simp [hZdef, hζdef]
  have hDm : ∀ s, @Measurable _ _ (mYsp (d := d) (MeasurableSpace.comap ζ inferInstance)) _ (D s) := by
    intro s
    have h1 : @Measurable _ _ (mYsp (d := d) (MeasurableSpace.comap ζ inferInstance)) _ (fun p : EthierKurtz.SDEState d × Ω => ψ s • p.1) :=
      (continuous_const_smul (ψ s)).measurable.comp
        (@measurable_fst _ _ _ (MeasurableSpace.comap ζ inferInstance))
    have h2 : @Measurable _ _ (mYsp (d := d) (MeasurableSpace.comap ζ inferInstance)) _ (fun p : EthierKurtz.SDEState d × Ω => Z s p.2) := by
      have e : (fun p : EthierKurtz.SDEState d × Ω => Z s p.2) =
          (fun z : Fin d → ℝ≥0 → ℝ => WithLp.toLp 2 (fun i => z i s)) ∘ ζ ∘ Prod.snd := by
        funext p; simp only [Function.comp, hZζ]
      rw [e]
      refine Measurable.comp ?_ (Measurable.comp (comap_measurable ζ)
        (@measurable_snd _ _ _ (MeasurableSpace.comap ζ inferInstance)))
      exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun i =>
        (measurable_pi_apply s).comp (measurable_pi_apply i))
    exact h1.add h2
  have hYm : ∀ x t, @Measurable _ _ (mYsp (d := d) (MeasurableSpace.comap ζ inferInstance)) _ (Y x t) := fun x t =>
    (@GPhNGIDiffusion.OccupationCLT.solution_adapted d _ (mYsp (d := d) (MeasurableSpace.comap ζ inferInstance)) b K hb σ D hDm Y hsolY x).2.1 t
  have hle : (mYsp (d := d) (MeasurableSpace.comap ζ inferInstance)) ≤ (inferInstance : MeasurableSpace (EthierKurtz.SDEState d × Ω)) :=
    by show _ ⊔ _ ≤ _ ⊔ _; exact sup_le_sup_left (MeasurableSpace.comap_mono hG) _
  have hYm' : ∀ x t, Measurable (Y x t) := fun x t => (hYm x t).mono hle le_rfl
  -- pathwise identification `X^x_T = Y^x_T(B_T, ·)`
  have hdrive : ∀ s ω, D s (B T ω, ω) = B s ω := by
    intro s ω; simp only [hDdef, hZdef]; abel
  have hpath : ∀ x ω, X x T ω = Y x T (B T ω, ω) := by
    intro x ω
    have := flow_unique b K hb (fun s => mv σ (B s ω)) (fun s => X x s ω)
      (fun s => Y x s (B T ω, ω)) ((hX x).1 ω) ((hY x).1 (B T ω, ω)) x
      (fun s => (hX x).2 ω s) (fun s => by rw [(hY x).2 (B T ω, ω) s, hdrive])
    exact congrFun this T
  have hsol : GPhNGIDiffusion.OccupationCLT.IsSolution b σ B X :=
    fun x ω => ⟨(hX x).1 ω, fun t => (hX x).2 ω t⟩
  have hXm : ∀ x t, Measurable (X x t) := fun x t =>
    (GPhNGIDiffusion.OccupationCLT.solution_adapted b K hb σ B hB.1 X hsol x).2.1 t
  -- constants
  obtain ⟨M, hM⟩ := exists_good Pr Z hZc T
  set good := {ω | ∀ r, r ≤ T → ‖Z r ω‖ ≤ M} with hgood
  set ρ : ℝ := 2 * ‖Lc σ⁻¹‖ * (1 + (R + T * ‖b 0‖ + ‖Lc σ‖ * M) *
    (1 + K * T * Real.exp (K * T))) with hρ
  set ε : ℝ := K * T * (‖Lc σ‖ * (1 + K * T * Real.exp (K * T))) with hε
  set L : ℝ≥0 := ‖Lc σ‖₊ + ε.toNNReal + 1 with hL
  set c : ℝ≥0∞ := ENNReal.ofReal (gaussianPDFReal 0 T ρ ^ d) with hc
  set p0 := Pr good with hp0
  set V1 := (volume : Measure (EthierKurtz.SDEState d)) (closedBall 0 1) with hV1
  have hV1pos : V1 ≠ 0 := (measure_closedBall_pos volume 0 one_pos).ne'
  have hV1fin : V1 ≠ ⊤ := measure_closedBall_lt_top.ne
  have hcpos : c ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos (gaussianPDFReal_pos _ _ _ hTne) d)).ne'
  have hL1 : (1 : ℝ≥0) ≤ L := le_add_self
  have hLpos : ((L : ℝ≥0∞) ^ d) ≠ 0 :=
    pow_ne_zero _ (ENNReal.coe_ne_zero.2 (ne_of_gt (lt_of_lt_of_le one_pos hL1)))
  have hLfin : ((L : ℝ≥0∞) ^ d) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hp0fin : p0 ≠ ⊤ := measure_ne_top _ _
  have hαfin : c * p0 * ((L : ℝ≥0∞) ^ d)⁻¹ * V1 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp0fin)
      (ENNReal.inv_ne_top.2 hLpos)) hV1fin
  refine ⟨(c * p0 * ((L : ℝ≥0∞) ^ d)⁻¹ * V1).toReal, ENNReal.toReal_pos
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hcpos hM.ne') (ENNReal.inv_ne_zero.2 hLfin)) hV1pos)
    hαfin, V1⁻¹ • volume.restrict (closedBall 0 1), ⟨?_⟩, ?_⟩
  · rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hV1pos hV1fin]
  intro x hx A hA
  rw [ENNReal.ofReal_toReal hαfin, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  have hLHS : c * p0 * ((L : ℝ≥0∞) ^ d)⁻¹ * V1 * (V1⁻¹ * volume (A ∩ closedBall 0 1)) =
      c * (p0 * (((L : ℝ≥0∞) ^ d)⁻¹ * volume (A ∩ closedBall 0 1))) := by
    rw [← mul_assoc (c * p0 * ((L : ℝ≥0∞) ^ d)⁻¹ * V1), mul_assoc (c * p0 * ((L : ℝ≥0∞) ^ d)⁻¹) V1,
      ENNReal.mul_inv_cancel hV1pos hV1fin, mul_one]
    ring
  rw [hLHS, law_eq b σ P hP Pr B hB X hX T x, Measure.map_apply (hXm x T) hA]
  have e1 : Pr (X x T ⁻¹' A) = ∫⁻ ω, A.indicator 1 (Y x T (B T ω, ω)) ∂Pr := by
    rw [← lintegral_indicator_one ((hXm x T) hA)]
    congr 1; funext ω
    have : (ω ∈ X x T ⁻¹' A) ↔ Y x T (B T ω, ω) ∈ A := by rw [mem_preimage, hpath x ω]
    simp only [Set.indicator, Pi.one_apply]
    split_ifs <;> tauto
  have hf : @Measurable _ ℝ≥0∞ (mYsp (d := d) (MeasurableSpace.comap ζ inferInstance)) _
      (fun p => A.indicator 1 (Y x T p)) := (measurable_one.indicator hA).comp (hYm x T)
  rw [e1, freeze (MeasurableSpace.comap (B T) inferInstance) (MeasurableSpace.comap ζ inferInstance)
    Pr hF hG hind (B T) (comap_measurable (B T)) (fun p => A.indicator 1 (Y x T p)) hf]
  set g : EthierKurtz.SDEState d → Ω → ℝ≥0∞ := fun v ω => A.indicator 1 (Y x T (v, ω)) with hgdef
  have hgm : Measurable (Function.uncurry g) := (measurable_one.indicator hA).comp (hYm' x T)
  -- the inner estimate on the good event
  have hinner : ∀ ω ∈ good, ((L : ℝ≥0∞) ^ d)⁻¹ * volume (A ∩ closedBall 0 1) ≤
      ∫⁻ v in closedBall 0 ρ, g v ω := by
    intro ω hω
    have hFm : Measurable fun v => Y x T (v, ω) := (hYm' x T).comp (measurable_id.prodMk measurable_const)
    have e2 : ∫⁻ v in closedBall 0 ρ, g v ω =
        volume ((fun v => Y x T (v, ω)) ⁻¹' A ∩ closedBall 0 ρ) := by
      have : (fun v => g v ω) = ((fun v => Y x T (v, ω)) ⁻¹' A).indicator 1 := by
        funext v
        by_cases hv : Y x T (v, ω) ∈ A <;> simp [hgdef, Set.indicator, hv]
      rw [this, lintegral_indicator_one (hFm hA), Measure.restrict_apply (hFm hA)]
    rw [e2, ENNReal.inv_mul_le_iff hLpos hLfin]
    have hcore := det_core b K hb σ hσ T ψ hψ1 hψT hsmall (fun r => Z r ω) M R hω x hx
      (fun v t => Y x t (v, ω)) (fun v => (hY x).1 (v, ω)) (fun v t => (hY x).2 (v, ω) t) A
    refine hcore.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine pow_le_pow_left₀ (by positivity) ?_ d
    exact ENNReal.coe_le_coe.2 le_self_add
  have hmeas : AEMeasurable (fun ω => ∫⁻ v in closedBall 0 ρ, g v ω) Pr :=
    (hgm.lintegral_prod_left' (μ := volume.restrict (closedBall 0 ρ))).aemeasurable
  calc c * (p0 * (((L : ℝ≥0∞) ^ d)⁻¹ * volume (A ∩ closedBall 0 1)))
      ≤ c * ∫⁻ ω, (∫⁻ v in closedBall 0 ρ, g v ω) ∂Pr := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        set q := ((L : ℝ≥0∞) ^ d)⁻¹ * volume (A ∩ closedBall 0 1)
        calc p0 * q = q * p0 := mul_comm _ _
          _ ≤ q * Pr {ω | q ≤ ∫⁻ v in closedBall 0 ρ, g v ω} :=
              mul_le_mul_of_nonneg_left (measure_mono fun ω hω => hinner ω hω) (by positivity)
          _ ≤ ∫⁻ ω, (∫⁻ v in closedBall 0 ρ, g v ω) ∂Pr := mul_meas_ge_le_lintegral₀ hmeas q
    _ = c * ∫⁻ v in closedBall 0 ρ, ∫⁻ ω, g v ω ∂Pr := by
        rw [lintegral_lintegral_swap hgm.aemeasurable]
    _ = ∫⁻ v, ∫⁻ ω, g v ω ∂Pr ∂(c • volume.restrict (closedBall 0 ρ)) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ v, ∫⁻ ω, g v ω ∂Pr ∂(Pr.map (B T)) :=
        lintegral_mono' (law_BT_lb Pr B hB T hTne ρ) le_rfl
