-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.transition_markov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:12:33.688692+00:00
-- url     : https://prove2.me/submissions/f65c845c-b3af-4e85-9502-d9917a9944b5

import Mathlib
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
import Theorems.hex_3c.hex_ae.Thm_GPhNGIDiffusion_OccupationCLT_brownian_past_indep_future
import Theorems.hex_b7.hex_09.Thm_EthierKurtz_exists_isStandardBrownian
import Theorems.hex_ea.hex_7d.Thm_EthierKurtz_IsStandardBrownian_shift
import Theorems.hex_49.hex_93.Thm_GPhNGIDiffusion_EMError_additiveSDE_flow_exists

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

open MarkovX GPhNGIDiffusion.EMError in
theorem solution {d : ℕ}
    (b : EthierKurtz.SDEState d → EthierKurtz.SDEState d) (K : ℝ≥0) (hb : LipschitzWith K b)
    (σ : Matrix (Fin d) (Fin d) ℝ)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : GPhNGIDiffusion.EMError.IsTransitionFunction b σ P) :
    (∀ t x, IsProbabilityMeasure (P t x)) ∧ (∀ t, Measurable (P t)) ∧
      ∀ s t x, P (s + t) x = (P s x).bind (P t) := by
  obtain ⟨Ω, mΩ, Pr, hPr, B, hB⟩ := EthierKurtz.exists_isStandardBrownian d
  obtain ⟨X, hX⟩ := GPhNGIDiffusion.EMError.additiveSDE_flow_exists b K hb σ B hB.2.1
  have hsol : GPhNGIDiffusion.OccupationCLT.IsSolution b σ B X :=
    fun x ω => ⟨(hX x).1 ω, fun t => (hX x).2 ω t⟩
  have hXm : ∀ x t, Measurable (X x t) := fun x t =>
    (GPhNGIDiffusion.OccupationCLT.solution_adapted b K hb σ B hB.1 X hsol x).2.1 t
  have hlaw := law_eq b σ P hP Pr B hB X hX
  have hjoint : ∀ t, Measurable (fun p : EthierKurtz.SDEState d × Ω => X p.1 t p.2) :=
    fun t => flow_meas mΩ b K hb σ B X hX t (fun x => hXm x t)
  have hprob : ∀ t x, IsProbabilityMeasure (P t x) := by
    intro t x; rw [hlaw]; exact Measure.isProbabilityMeasure_map (hXm x t).aemeasurable
  have hmeasP : ∀ t, Measurable (P t) := by
    intro t
    have e : P t = fun x => Pr.map (X x t) := funext (hlaw t)
    rw [e]
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hS : MeasurableSet {p : EthierKurtz.SDEState d × Ω | X p.1 t p.2 ∈ A} := hjoint t hA
    have : (fun x => Pr.map (X x t) A) = fun x => Pr (Prod.mk x ⁻¹' {p | X p.1 t p.2 ∈ A}) := by
      funext x; rw [Measure.map_apply (hXm x t) hA]; rfl
    rw [this]
    exact measurable_measure_prodMk_left hS
  refine ⟨hprob, hmeasP, fun s t x => ?_⟩
  -- the shifted Brownian motion and its flow
  set B' : ℝ≥0 → Ω → EthierKurtz.SDEState d := fun u ω => B (s + u) ω - B s ω with hB'def
  have hB' : EthierKurtz.IsStandardBrownian Pr B' := hB.shift s
  obtain ⟨Y, hY⟩ := GPhNGIDiffusion.EMError.additiveSDE_flow_exists b K hb σ B' hB'.2.1
  have hsolY : GPhNGIDiffusion.OccupationCLT.IsSolution b σ B' Y :=
    fun x ω => ⟨(hY x).1 ω, fun t => (hY x).2 ω t⟩
  have hlawY := law_eq b σ P hP Pr B' hB' Y hY
  -- pathwise identity
  have hpath : ∀ ω, X x (s + t) ω = Y (X x s ω) t ω := by
    intro ω
    have := flow_unique b K hb (fun u => mv σ (B' u ω)) (fun u => X x (s + u) ω)
      (fun u => Y (X x s ω) u ω) (((hX x).1 ω).comp (continuous_const.add continuous_id))
      ((hY (X x s ω)).1 ω) (X x s ω)
      (fun u => shift_eq b hb.continuous σ B (X x) x (hX x) s ω u)
      (fun u => (hY (X x s ω)).2 ω u)
    exact congrFun this t
  -- σ-algebras
  set Φ : Ω → (ℝ≥0 × Fin d → ℝ) := fun ω p => B (s + p.1) ω p.2 - B s ω p.2 with hΦ
  have hind : Indep (pastSA B s) (futSA B s) Pr :=
    GPhNGIDiffusion.OccupationCLT.brownian_past_indep_future Pr B hB s
  have hF : pastSA B s ≤ mΩ := iSup_le fun r => (hB.1 r.1).comap_le
  have hBc : ∀ (u : ℝ≥0) (i : Fin d), Measurable fun ω => B u ω i := fun u i =>
    (EuclideanSpace.proj i).continuous.measurable.comp (hB.1 u)
  have hΦm : Measurable Φ := by
    refine measurable_pi_lambda _ fun p => ?_
    exact (hBc _ p.2).sub (hBc _ p.2)
  have hG : futSA B s ≤ mΩ := hΦm.comap_le
  have hB'G : ∀ u, Measurable[futSA B s] (B' u) := by
    intro u
    have h1 : B' u = (fun F : ℝ≥0 × Fin d → ℝ => WithLp.toLp 2 fun i => F (u, i)) ∘ Φ := by
      funext ω; ext i; simp [hB'def, hΦ]
    rw [h1]
    refine Measurable.comp ?_ (comap_measurable (m := inferInstance) Φ)
    exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun i =>
      measurable_pi_apply _)
  have hYG : ∀ y, Measurable[futSA B s] (Y y t) := by
    intro y
    have h := (GPhNGIDiffusion.OccupationCLT.solution_adapted b K hb σ B' (fun u =>
      (hB'G u).mono hG le_rfl) Y hsolY y).1 t
    exact h.mono (iSup_le fun r => (hB'G r.1).comap_le) le_rfl
  have hYjoint := flow_meas (futSA B s) b K hb σ B' Y hY t hYG
  have hXs : Measurable[pastSA B s] (X x s) :=
    (GPhNGIDiffusion.OccupationCLT.solution_adapted b K hb σ B hB.1 X hsol x).1 s
  -- conclude
  ext A hA
  rw [Measure.bind_apply hA (hmeasP t).aemeasurable, hlaw (s + t) x,
    Measure.map_apply (hXm x (s + t)) hA]
  have e1 : Pr (X x (s + t) ⁻¹' A) = ∫⁻ ω, A.indicator 1 (Y (X x s ω) t ω) ∂Pr := by
    rw [← lintegral_indicator_one ((hXm x (s + t)) hA)]
    congr 1; funext ω
    have : (ω ∈ X x (s + t) ⁻¹' A) ↔ Y (X x s ω) t ω ∈ A := by
      rw [Set.mem_preimage, hpath ω]
    simp only [Set.indicator, Pi.one_apply]
    split_ifs with h1 h2 h2 <;> tauto
  rw [e1]
  have hf : @Measurable (EthierKurtz.SDEState d × Ω) ℝ≥0∞ (@Prod.instMeasurableSpace _ _ _ (futSA B s)) _
      (fun p => A.indicator 1 (Y p.1 t p.2)) :=
    (measurable_one.indicator hA).comp hYjoint
  rw [freeze (pastSA B s) (futSA B s) Pr hF hG hind (X x s) hXs (fun p => A.indicator 1 (Y p.1 t p.2)) hf]
  rw [← hlaw s x]
  refine lintegral_congr fun y => ?_
  rw [hlawY t y, Measure.map_apply ((hYG y).mono hG le_rfl) hA,
    ← lintegral_indicator_one (((hYG y).mono hG le_rfl) hA)]
  rfl
