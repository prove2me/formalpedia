-- Prove2me | solution 1 for PersuasionStopping.CentralBank.thresholds_exist
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:05:00.999413+00:00
-- url     : https://prove2.me/submissions/2d96f986-9539-48c8-80c9-fb8e93b21495

import Mathlib
import Definitions.hex_f6.hex_37.Def_PersuasionStopping_CentralBank
import Theorems.hex_c1.hex_d8.Thm_TeschlODE_IVP_peano_existence

open MeasureTheory Set Filter Topology
open scoped ENNReal
open PersuasionStopping.CentralBank

namespace THRAux




theorem peano3 (g1 g2 g3 : ℝ × ℝ → ℝ) (hg1 : Continuous g1) (hg2 : Continuous g2)
    (hg3 : Continuous g3) (K : ℝ) (hK1 : ∀ p, |g1 p| ≤ K) (hK2 : ∀ p, |g2 p| ≤ K)
    (hK3 : ∀ p, |g3 p| ≤ K) (S : ℝ) (hS : 0 < S) (a0 b0 c0 : ℝ) :
    ∃ a b c : ℝ → ℝ, a 0 = a0 ∧ b 0 = b0 ∧ c 0 = c0 ∧
      ∀ s ∈ Icc (0 : ℝ) S,
        HasDerivWithinAt a (g1 (a s, b s)) (Icc 0 S) s ∧
        HasDerivWithinAt b (g2 (a s, b s)) (Icc 0 S) s ∧
        HasDerivWithinAt c (g3 (a s, b s)) (Icc 0 S) s := by
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK1 (0, 0))
  let v : ℝ × EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ) := fun p =>
    ![g1 (p.2 0, p.2 1), g2 (p.2 0, p.2 1), g3 (p.2 0, p.2 1)]
  let f : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => WithLp.toLp 2 (v p)
  have hc0 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (p.2 0, p.2 1) := by
    refine Continuous.prodMk ?_ ?_
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_snd
  have hv : Continuous v := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hg1.comp hc0
    · exact hg2.comp hc0
    · exact hg3.comp hc0
  have hf : Continuous f := (PiLp.continuous_toLp 2 _).comp hv
  have hfb : ∀ p, ‖f p‖ ≤ 2 * K := by
    intro p
    have h2 : ‖f p‖ ^ 2 ≤ (2 * K) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [f, v, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      have e1 := hK1 (p.2 0, p.2 1)
      have e2 := hK2 (p.2 0, p.2 1)
      have e3 := hK3 (p.2 0, p.2 1)
      have f1 : g1 (p.2 0, p.2 1) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1 2
      have f2 : g2 (p.2 0, p.2 1) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e2 2
      have f3 : g3 (p.2 0, p.2 1) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e3 2
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h2
  let x0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a0, b0, c0]
  set δ : ℝ := 2 * K * S + 1 with hδdef
  have hδ : 0 < δ := by positivity
  have hV : IsCompact (Icc (0 : ℝ) (0 + S) ×ˢ Metric.closedBall x0 δ) :=
    isCompact_Icc.prod (isCompact_closedBall x0 δ)
  have hVne : (Icc (0 : ℝ) (0 + S) ×ˢ Metric.closedBall x0 δ).Nonempty :=
    ⟨(0, x0), ⟨⟨le_rfl, by linarith⟩, Metric.mem_closedBall_self hδ.le⟩⟩
  obtain ⟨p0, hp0, hmax⟩ := hV.exists_isMaxOn hVne (continuous_norm.comp hf).continuousOn
  have hG : IsGreatest ((fun p => ‖f p‖) '' (Icc (0 : ℝ) (0 + S) ×ˢ Metric.closedBall x0 δ))
      ‖f p0‖ := ⟨⟨p0, hp0, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact hmax hp⟩
  obtain ⟨x, hx0, hsol⟩ := (TeschlODE.IVP.peano_existence f 0 S δ x0 hS hδ).1
    hf.continuousOn _ hG
  have hite : (if ‖f p0‖ = 0 then S else min S (δ / ‖f p0‖)) = S := by
    split_ifs with h
    · rfl
    · have hpos : 0 < ‖f p0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      apply min_eq_left
      rw [le_div_iff₀ hpos]
      have := hfb p0
      nlinarith
  rw [hite, zero_add] at hsol
  refine ⟨fun s => x s 0, fun s => x s 1, fun s => x s 2, ?_, ?_, ?_, ?_⟩
  · simp [hx0, x0]
  · simp [hx0, x0]
  · simp [hx0, x0]
  intro s hs
  have hd := (hsol s hs).2
  have hcomp : ∀ i : Fin 3, HasDerivWithinAt (fun s => x s i) (f (s, x s) i) (Icc 0 S) s :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s hd
  refine ⟨?_, ?_, ?_⟩
  · simpa [f, v] using hcomp 0
  · simpa [f, v] using hcomp 1
  · simpa [f, v] using hcomp 2





theorem inv_exists (τ : ℝ → ℝ) (se : ℝ) (hse : 0 < se) (hc : ContinuousOn τ (Icc 0 se))
    (hm : StrictMonoOn τ (Icc 0 se)) (h0 : τ 0 = 0) :
    ∃ σ : ℝ → ℝ, (∀ t ∈ Icc 0 (τ se), σ t ∈ Icc 0 se ∧ τ (σ t) = t) ∧ σ 0 = 0 ∧
      σ (τ se) = se ∧ StrictMonoOn σ (Icc 0 (τ se)) ∧ ContinuousOn σ (Icc 0 (τ se)) ∧
      (∀ t ∈ Ioo 0 (τ se), σ t ∈ Ioo 0 se) ∧
      ∀ t ∈ Ioo 0 (τ se), ∀ d : ℝ, d ≠ 0 → HasDerivAt τ d (σ t) → HasDerivAt σ d⁻¹ t := by
  set T := τ se with hTdef
  have hse0 : (0 : ℝ) ∈ Icc 0 se := ⟨le_rfl, hse.le⟩
  have hsese : se ∈ Icc 0 se := ⟨hse.le, le_rfl⟩
  have hT : 0 < T := by rw [← h0]; exact hm hse0 hsese hse
  have hsurj : ∀ t ∈ Icc 0 T, ∃ s ∈ Icc 0 se, τ s = t := by
    intro t ht
    have := intermediate_value_Icc hse.le hc (by rw [h0]; exact ht)
    exact this
  set σ := Function.invFunOn τ (Icc 0 se) with hσdef
  have hσ : ∀ t ∈ Icc 0 T, σ t ∈ Icc 0 se ∧ τ (σ t) = t := fun t ht =>
    ⟨Function.invFunOn_mem (hsurj t ht), Function.invFunOn_eq (hsurj t ht)⟩
  have hleft : ∀ s ∈ Icc 0 se, σ (τ s) = s := fun s hs => hm.injOn.leftInvOn_invFunOn hs
  have hσ0 : σ 0 = 0 := by have := hleft 0 hse0; rwa [h0] at this
  have hσT : σ T = se := hleft se hsese
  have hmono : StrictMonoOn σ (Icc 0 T) := by
    intro t1 h1 t2 h2 h12
    by_contra h
    push Not at h
    have := hm.monotoneOn (hσ t2 h2).1 (hσ t1 h1).1 h
    rw [(hσ t1 h1).2, (hσ t2 h2).2] at this
    linarith
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hioo : ∀ t ∈ Ioo 0 (τ se), σ t ∈ Ioo 0 se := by
    intro t ht
    have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    constructor
    · have := hmono hT0 ht' ht.1; rwa [hσ0] at this
    · have := hmono ht' hTT ht.2; rwa [hσT] at this
  have himg : σ '' Icc 0 T = Icc 0 se := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩; exact (hσ t ht).1
    · intro hs
      refine ⟨τ s, ⟨?_, ?_⟩, hleft s hs⟩
      · rw [← h0]; exact hm.monotoneOn hse0 hs hs.1
      · exact hm.monotoneOn hs hsese hs.2
  have hcontAt : ∀ t ∈ Ioo 0 T, ContinuousAt σ t := by
    intro t ht
    have hst := hioo t ht
    refine continuousAt_of_monotoneOn_of_image_mem_nhds hmono.monotoneOn
      (Icc_mem_nhds ht.1 ht.2) ?_
    rw [himg]; exact Icc_mem_nhds hst.1 hst.2
  refine ⟨σ, hσ, hσ0, hσT, hmono, ?_, hioo, ?_⟩
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      refine (continuousWithinAt_right_of_monotoneOn_of_image_mem_nhdsWithin hmono.monotoneOn
        (Icc_mem_nhdsGE hT) ?_).mono Icc_subset_Ici_self
      rw [himg, hσ0]; exact Icc_mem_nhdsGE hse
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · subst h'
      refine (continuousWithinAt_left_of_monotoneOn_of_image_mem_nhdsWithin hmono.monotoneOn
        (Icc_mem_nhdsLE hT) ?_).mono Icc_subset_Iic_self
      rw [himg, hσT]; exact Icc_mem_nhdsLE hse
    exact (hcontAt t ⟨h, h'⟩).continuousWithinAt
  · intro t ht d hd hτ
    refine HasDerivAt.of_local_left_inverse (hcontAt t ht) hτ hd ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact (hσ y (Ioo_subset_Icc_self hy)).2

theorem le_at_end (f : ℝ → ℝ) (S se c : ℝ) (hf : ContinuousOn f (Icc 0 S)) (hse : 0 < se)
    (hseS : se ≤ S) (h : ∀ s ∈ Ico 0 se, f s ≤ c) : f se ≤ c := by
  have hcl : se ∈ closure (Ico 0 se) := by
    rw [closure_Ico hse.ne]; exact ⟨hse.le, le_rfl⟩
  have hcw : ContinuousWithinAt f (Ico 0 se) se :=
    (hf se ⟨hse.le, hseS⟩).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hseS))
  exact ContinuousWithinAt.closure_le hcl hcw continuousWithinAt_const h





noncomputable def clamp (x : ℝ) : ℝ := max 0 (min x 1)

theorem clamp_mem (x : ℝ) : clamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clamp_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : clamp x = x := by
  unfold clamp; rw [min_eq_left h.2, max_eq_right h.1]

theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_id.min continuous_const)

theorem densExt_eq (dens : ℝ → ℝ) (x : ℝ) : densExt dens x = dens (clamp x) := rfl

section
variable {dens : ℝ → ℝ} (hd : IsRegularDensity dens)
include hd

theorem densExt_cont : Continuous (densExt dens) :=
  hd.1.comp_continuous continuous_clamp clamp_mem

theorem densExt_pos (x : ℝ) : 0 < densExt dens x := hd.2.1 _ (clamp_mem x)

theorem densExt_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : densExt dens x = dens x := by
  rw [densExt_eq, clamp_of_mem h]

theorem dens_bounds : ∃ lo hi : ℝ, 0 < lo ∧ ∀ x, lo ≤ densExt dens x ∧ densExt dens x ≤ hi := by
  obtain ⟨x1, hx1, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ)) hd.1
  obtain ⟨x2, hx2, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ)) hd.1
  refine ⟨dens x1, dens x2, hd.2.1 x1 hx1, fun x => ⟨hmin (clamp_mem x), hmax (clamp_mem x)⟩⟩

theorem Mt_hasDerivAt (x : ℝ) : HasDerivAt (cdfOf (densExt dens)) (densExt dens x) x :=
  ((densExt_cont hd).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem Mt_mono : Monotone (cdfOf (densExt dens)) :=
  monotone_of_hasDerivAt_nonneg (fun x => Mt_hasDerivAt hd x) (fun x => (densExt_pos hd x).le)

theorem Mt_zero : cdfOf (densExt dens) 0 = 0 := intervalIntegral.integral_same

theorem Mt_eq {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : cdfOf (densExt dens) x = cdfOf dens x := by
  unfold cdfOf
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le h.1] at hy
  exact densExt_of_mem hd ⟨hy.1, hy.2.trans h.2⟩

theorem Mt_one : cdfOf (densExt dens) 1 = 1 := by
  rw [Mt_eq hd ⟨zero_le_one, le_rfl⟩]; exact hd.2.2

theorem Mt_clamp_nonneg (x : ℝ) : 0 ≤ cdfOf (densExt dens) (clamp x) := by
  rw [← Mt_zero hd]; exact Mt_mono hd (clamp_mem x).1

theorem Mt_clamp_le_one (x : ℝ) : cdfOf (densExt dens) (clamp x) ≤ 1 := by
  rw [← Mt_one hd]; exact Mt_mono hd (clamp_mem x).2

theorem Mt_lt_one {x : ℝ} (h : x < 1) : cdfOf (densExt dens) x < 1 := by
  have hc := densExt_cont hd
  have e : cdfOf (densExt dens) 1 - cdfOf (densExt dens) x = ∫ y in x..1, densExt dens y := by
    unfold cdfOf
    exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have hpos : 0 < ∫ y in x..1, densExt dens y :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
      (fun y _ => densExt_pos hd y) h
  rw [Mt_one hd] at e
  linarith

theorem G_hasDerivAt (x : ℝ) :
    HasDerivAt (fun u => ∫ y in (0 : ℝ)..u, y * densExt dens y) (x * densExt dens x) x :=
  ((continuous_id.mul (densExt_cont hd)).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem prior_integral :
    ∫ θ in Iio (1 / 2 : ℝ), θ ∂(priorOf dens) = ∫ y in (0 : ℝ)..(1 / 2), y * densExt dens y := by
  have hc := densExt_cont hd
  have hpr : priorOf dens =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (densExt dens x)) := by
    unfold priorOf
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [densExt_of_mem hd hx]
  rw [hpr, setIntegral_withDensity_eq_setIntegral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio (1 / 2 : ℝ) ∩ Icc 0 1 = Ico 0 (1 / 2) := by
    ext y; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [hset, intervalIntegral.integral_of_le (by norm_num), integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (densExt_pos hd y).le, mul_comm]

end


/-- The time-changed, time-reversed field (clamped). -/
noncomputable def g1 (dens : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  (cdfOf (densExt dens) (clamp p.1) + 1 - cdfOf (densExt dens) (clamp p.2)) * r * clamp p.2 /
    densExt dens p.1

noncomputable def g2 (r : ℝ) (p : ℝ × ℝ) : ℝ := -(clamp p.2 - clamp p.1) * r * clamp p.2

noncomputable def g3 (p : ℝ × ℝ) : ℝ := 1 / 2 - clamp p.1

theorem clamp_ge_half {y : ℝ} (h : 1 / 2 ≤ y) : 1 / 2 ≤ clamp y := by
  unfold clamp
  exact le_trans (le_min h (by norm_num)) (le_max_right _ _)

theorem g2_nonpos {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2) (hb : 1 / 2 ≤ b) :
    g2 r (a, b) ≤ 0 := by
  unfold g2
  have hca : clamp a = a := clamp_of_mem ⟨ha, by linarith⟩
  have hcb := clamp_ge_half hb
  simp only [hca]
  have h1 : 0 ≤ clamp b - a := by linarith
  have h2 : 0 ≤ (clamp b - a) * r * clamp b := by positivity
  linarith [h2]

section
variable {dens : ℝ → ℝ} (hd : IsRegularDensity dens)
include hd

theorem Mt_continuous : Continuous (cdfOf (densExt dens)) :=
  continuous_iff_continuousAt.2 fun x => (Mt_hasDerivAt hd x).continuousAt

theorem g1_nonneg {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) : 0 ≤ g1 dens r p := by
  unfold g1
  have h1 := Mt_clamp_nonneg hd p.1
  have h2 := Mt_clamp_le_one hd p.2
  have h3 := (clamp_mem p.2).1
  have h4 := densExt_pos hd p.1
  have : 0 ≤ cdfOf (densExt dens) (clamp p.1) + 1 - cdfOf (densExt dens) (clamp p.2) := by linarith
  positivity

/-- Phase A: the clamped system has a solution until the exit time `se`. -/
theorem phaseA {r m0 : ℝ} (hr : 0 < r) (hm0 : 1 / 2 ≤ m0) (hm1 : m0 < 1) :
    ∃ se : ℝ, 0 < se ∧ ∃ a b τ : ℝ → ℝ, a 0 = 0 ∧ b 0 = 1 ∧ τ 0 = 0 ∧
      ContinuousOn a (Icc 0 se) ∧ ContinuousOn b (Icc 0 se) ∧ ContinuousOn τ (Icc 0 se) ∧
      (∀ s ∈ Ioo 0 se, HasDerivAt a (g1 dens r (a s, b s)) s ∧ HasDerivAt b (g2 r (a s, b s)) s ∧
        HasDerivAt τ (g3 (a s, b s)) s) ∧
      MonotoneOn a (Icc 0 se) ∧
      (∀ s ∈ Ico 0 se, m0 < b s ∧ a s < 1 / 2) ∧ (b se ≤ m0 ∨ 1 / 2 ≤ a se) := by
  obtain ⟨lo, hi, hlo, hb⟩ := dens_bounds hd
  have hhi : 0 < hi := lt_of_lt_of_le (densExt_pos hd 0) (hb 0).2
  set κ := 1 - cdfOf (densExt dens) (3 / 4) with hκ
  have hκpos : 0 < κ := by have := Mt_lt_one hd (x := 3 / 4) (by norm_num); linarith
  set k := κ * r / 2 / hi with hk
  have hkpos : 0 < k := by positivity
  set s1 := 8 / r with hs1
  set s2 := s1 + 1 / k with hs2
  set S := s2 + 1 with hS
  have hs1pos : 0 < s1 := by positivity
  have hs12 : s1 < s2 := by have : 0 < 1 / k := by positivity
                            linarith
  have hSpos : 0 < S := by linarith
  set K := 2 * r / lo + r + 1 with hK
  have hcM := Mt_continuous hd
  have hcD := densExt_cont hd
  have cg1 : Continuous (g1 dens r) := by
    unfold g1
    refine Continuous.div ?_ (hcD.comp continuous_fst) fun p => (densExt_pos hd _).ne'
    exact (((hcM.comp (continuous_clamp.comp continuous_fst)).add continuous_const).sub
      (hcM.comp (continuous_clamp.comp continuous_snd))).mul continuous_const |>.mul
      (continuous_clamp.comp continuous_snd)
  have cg2 : Continuous (g2 r) := by
    unfold g2
    exact (((continuous_clamp.comp continuous_snd).sub
      (continuous_clamp.comp continuous_fst)).neg.mul continuous_const).mul
      (continuous_clamp.comp continuous_snd)
  have cg3 : Continuous g3 := by
    unfold g3; exact continuous_const.sub (continuous_clamp.comp continuous_fst)
  have bg1 : ∀ p, |g1 dens r p| ≤ K := by
    intro p
    rw [abs_of_nonneg (g1_nonneg hd hr p)]
    unfold g1
    have h1 := Mt_clamp_nonneg hd p.1
    have h1' := Mt_clamp_le_one hd p.1
    have h2 := Mt_clamp_le_one hd p.2
    have h2' := Mt_clamp_nonneg hd p.2
    have h3 := clamp_mem p.2
    have h4 := densExt_pos hd p.1
    have h5 := (hb p.1).1
    have hX : (cdfOf (densExt dens) (clamp p.1) + 1 - cdfOf (densExt dens) (clamp p.2)) * r *
        clamp p.2 ≤ 2 * r := by
      have e1 : 0 ≤ cdfOf (densExt dens) (clamp p.1) + 1 - cdfOf (densExt dens) (clamp p.2) := by
        linarith
      have e2 : cdfOf (densExt dens) (clamp p.1) + 1 - cdfOf (densExt dens) (clamp p.2) ≤ 2 := by
        linarith
      have e3 : (cdfOf (densExt dens) (clamp p.1) + 1 - cdfOf (densExt dens) (clamp p.2)) * r ≤
          2 * r := by nlinarith
      nlinarith [h3.1, h3.2]
    have : (cdfOf (densExt dens) (clamp p.1) + 1 - cdfOf (densExt dens) (clamp p.2)) * r *
        clamp p.2 / densExt dens p.1 ≤ 2 * r / lo := by
      rw [div_le_div_iff₀ h4 hlo]
      have e0 : 0 ≤ (cdfOf (densExt dens) (clamp p.1) + 1 - cdfOf (densExt dens) (clamp p.2)) * r *
          clamp p.2 := by
        have : 0 ≤ cdfOf (densExt dens) (clamp p.1) + 1 - cdfOf (densExt dens) (clamp p.2) := by
          linarith
        have := h3.1
        positivity
      nlinarith
    linarith
  have bg2 : ∀ p, |g2 r p| ≤ K := by
    intro p
    unfold g2
    have h1 := clamp_mem p.1
    have h2 := clamp_mem p.2
    have hlo2 : 0 < 2 * r / lo := by positivity
    rw [abs_le]
    have hxy : clamp p.1 * clamp p.2 ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
    have hyy : clamp p.2 * clamp p.2 ≤ 1 := by nlinarith [h2.1, h2.2]
    have hxy0 : 0 ≤ clamp p.1 * clamp p.2 := mul_nonneg h1.1 h2.1
    have hyy0 : 0 ≤ clamp p.2 * clamp p.2 := mul_nonneg h2.1 h2.1
    have e : -(clamp p.2 - clamp p.1) * r * clamp p.2 =
        r * (clamp p.1 * clamp p.2) - r * (clamp p.2 * clamp p.2) := by ring
    rw [e]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hyy hr.le, mul_nonneg hr.le hxy0]
    · nlinarith [mul_le_mul_of_nonneg_left hxy hr.le, mul_nonneg hr.le hyy0]
  have bg3 : ∀ p, |g3 p| ≤ K := by
    intro p
    unfold g3
    have h1 := clamp_mem p.1
    have hlo2 : 0 < 2 * r / lo := by positivity
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  obtain ⟨a, b, τ, ha0, hb0, hτ0, hsol⟩ :=
    peano3 (g1 dens r) (g2 r) g3 cg1 cg2 cg3 K bg1 bg2 bg3 S hSpos 0 1 0
  -- continuity and interior derivatives on [0, S]
  have ca : ContinuousOn a (Icc 0 S) := fun s hs => (hsol s hs).1.continuousWithinAt
  have cb : ContinuousOn b (Icc 0 S) := fun s hs => (hsol s hs).2.1.continuousWithinAt
  have cτ : ContinuousOn τ (Icc 0 S) := fun s hs => (hsol s hs).2.2.continuousWithinAt
  have hder : ∀ s ∈ Ioo 0 S, HasDerivAt a (g1 dens r (a s, b s)) s ∧
      HasDerivAt b (g2 r (a s, b s)) s ∧ HasDerivAt τ (g3 (a s, b s)) s := by
    intro s hs
    have hmem : Icc 0 S ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have h := hsol s (Ioo_subset_Icc_self hs)
    exact ⟨h.1.hasDerivAt hmem, h.2.1.hasDerivAt hmem, h.2.2.hasDerivAt hmem⟩
  have amono : MonotoneOn a (Icc 0 S) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 S) ca ?_ ?_
      (f' := fun x => g1 dens r (a x, b x))
    · intro x hx; rw [interior_Icc] at hx ⊢; exact (hder x hx).1.hasDerivWithinAt
    · intro x _; exact g1_nonneg hd hr _
  have anonneg : ∀ s ∈ Icc 0 S, 0 ≤ a s := fun s hs => by
    rw [← ha0]; exact amono ⟨le_rfl, hSpos.le⟩ hs hs.1
  -- the region lemma
  have region : ∀ s' ∈ Ioc 0 S, (∀ s ∈ Ico 0 s', m0 < b s ∧ a s < 1 / 2) →
      AntitoneOn b (Icc 0 s') := by
    intro s' hs' hreg
    have hsub : Icc 0 s' ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs'.2
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s') (cb.mono hsub) ?_ ?_
      (f' := fun x => g2 r (a x, b x))
    · intro x hx; rw [interior_Icc] at hx ⊢
      exact (hder x ⟨hx.1, lt_of_lt_of_le hx.2 hs'.2⟩).2.1.hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hr' := hreg x ⟨hx.1.le, hx.2⟩
      exact g2_nonpos hr (anonneg x ⟨hx.1.le, (lt_of_lt_of_le hx.2 hs'.2).le⟩) hr'.2.le
        (by linarith [hr'.1])
  -- the exit set
  set E := Icc 0 S ∩ (fun s => (a s, b s)) ⁻¹' {p : ℝ × ℝ | p.2 ≤ m0 ∨ 1 / 2 ≤ p.1} with hE
  have hEne : E.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hreg : ∀ s ∈ Icc 0 S, m0 < b s ∧ a s < 1 / 2 := by
      intro s hs
      have : s ∉ E := by rw [hne]; exact Set.notMem_empty s
      simp only [hE, mem_inter_iff, mem_preimage, mem_ofPred_eq, not_and, not_or, not_le] at this
      exact this hs
    have banti := region S ⟨hSpos, le_rfl⟩ (fun s hs => hreg s (Ico_subset_Icc_self hs))
    have hs1S : s1 ∈ Icc 0 S := ⟨hs1pos.le, by linarith⟩
    have hs2S : s2 ∈ Icc 0 S := ⟨by linarith, by linarith⟩
    -- step 1: b s1 ≤ 3/4
    have hb1 : b s1 ≤ 3 / 4 := by
      by_contra hcon
      push Not at hcon
      have hphi : AntitoneOn (fun x => b x + 3 * r / 16 * x) (Icc 0 s1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s1)
          ((cb.mono (Icc_subset_Icc le_rfl hs1S.2)).add (continuousOn_const.mul continuousOn_id))
          ?_ ?_ (f' := fun x => g2 r (a x, b x) + 3 * r / 16 * 1)
        · intro x hx; rw [interior_Icc] at hx ⊢
          exact ((hder x ⟨hx.1, by linarith [hx.2]⟩).2.1.add
            ((hasDerivAt_id x).const_mul (3 * r / 16))).hasDerivWithinAt
        · intro x hx; rw [interior_Icc] at hx
          have hxS : x ∈ Icc 0 S := ⟨hx.1.le, by linarith [hx.2]⟩
          have hbx : b s1 ≤ b x := banti ⟨hx.1.le, by linarith [hx.2]⟩ hs1S hx.2.le
          have hbx1 : b x ≤ 1 := by rw [← hb0]; exact banti ⟨le_rfl, hSpos.le⟩ hxS hxS.1
          have hax := hreg x hxS
          have ha0' := anonneg x hxS
          unfold g2
          rw [clamp_of_mem ⟨by linarith, hbx1⟩, clamp_of_mem ⟨ha0', by linarith⟩]
          have h316 : (1 / 4) * (3 / 4) ≤ (b x - a x) * b x :=
            mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left h316 hr.le]
      have := hphi ⟨le_rfl, hs1pos.le⟩ ⟨hs1pos.le, le_rfl⟩ hs1pos.le
      simp only [hb0, mul_zero, add_zero] at this
      have e : 3 * r / 16 * s1 = 3 / 2 := by rw [hs1]; field_simp; norm_num
      linarith
    -- step 2: a grows at rate ≥ k on [s1, s2]
    have hpsi : MonotoneOn (fun x => a x - k * x) (Icc s1 s2) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s1 s2)
        ((ca.mono (Icc_subset_Icc hs1pos.le hs2S.2)).sub (continuousOn_const.mul continuousOn_id))
        ?_ ?_ (f' := fun x => g1 dens r (a x, b x) - k * 1)
      · intro x hx; rw [interior_Icc] at hx ⊢
        exact ((hder x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1.sub
          ((hasDerivAt_id x).const_mul k)).hasDerivWithinAt
      · intro x hx; rw [interior_Icc] at hx
        have hxS : x ∈ Icc 0 S := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hbx : b x ≤ b s1 := banti hs1S hxS hx.1.le
        have hbx1 : b x ≤ 1 := by rw [← hb0]; exact banti ⟨le_rfl, hSpos.le⟩ hxS hxS.1
        have hax := hreg x hxS
        have ha0' := anonneg x hxS
        have hMb : cdfOf (densExt dens) (b x) ≤ cdfOf (densExt dens) (3 / 4) :=
          Mt_mono hd (by linarith)
        have hMa : 0 ≤ cdfOf (densExt dens) (a x) := by
          rw [← Mt_zero hd]; exact Mt_mono hd ha0'
        have hDa := (hb (a x)).2
        have hDpos := densExt_pos hd (a x)
        simp only [mul_one, sub_nonneg]
        unfold g1
        rw [clamp_of_mem ⟨by linarith, hbx1⟩, clamp_of_mem ⟨ha0', by linarith⟩]
        rw [hk, div_le_div_iff₀ hhi hDpos]
        have e1 : κ ≤ cdfOf (densExt dens) (a x) + 1 - cdfOf (densExt dens) (b x) := by
          rw [hκ]; linarith
        have hbh : 1 / 2 ≤ b x := by linarith [hax.1]
        have e1' : κ * (1 / 2) ≤ (cdfOf (densExt dens) (a x) + 1 - cdfOf (densExt dens) (b x)) * b x :=
          mul_le_mul e1 hbh (by norm_num) (by linarith)
        have e2 : κ * r / 2 ≤ (cdfOf (densExt dens) (a x) + 1 - cdfOf (densExt dens) (b x)) * r *
            b x := by nlinarith [mul_le_mul_of_nonneg_right e1' hr.le]
        have hk0 : 0 ≤ κ * r / 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hDa hk0, mul_le_mul_of_nonneg_right e2 hhi.le]
    have := hpsi ⟨le_rfl, hs12.le⟩ ⟨hs12.le, le_rfl⟩ hs12.le
    simp only at this
    have e : k * s2 - k * s1 = 1 := by rw [hs2]; field_simp; ring
    have ha1 := anonneg s1 hs1S
    have ha2 := (hreg s2 hs2S).2
    linarith
  have hEcl : IsClosed E := by
    refine ContinuousOn.preimage_isClosed_of_isClosed (ca.prodMk cb) isClosed_Icc ?_
    exact (isClosed_le continuous_snd continuous_const).union
      (isClosed_le continuous_const continuous_fst)
  have hEbdd : BddBelow E := ⟨0, fun s hs => hs.1.1⟩
  set se := sInf E with hse
  have hseE : se ∈ E := hEcl.csInf_mem hEne hEbdd
  have hse0 : 0 ≤ se := hseE.1.1
  have hseS : se ≤ S := hseE.1.2
  have hsepos : 0 < se := by
    rcases eq_or_lt_of_le hse0 with h | h
    · exfalso
      have h0E : (0 : ℝ) ∈ E := by rw [h]; exact hseE
      have := h0E.2
      simp only [mem_preimage, mem_ofPred_eq, ha0, hb0] at this
      rcases this with h1 | h1 <;> linarith
    · exact h
  have hregse : ∀ s ∈ Ico 0 se, m0 < b s ∧ a s < 1 / 2 := by
    intro s hs
    have hsS : s ∈ Icc 0 S := ⟨hs.1, by linarith [hs.2]⟩
    have hnot : s ∉ E := fun hsE => by
      have := csInf_le hEbdd hsE
      rw [← hse] at this; linarith [hs.2]
    simp only [hE, mem_inter_iff, mem_preimage, mem_ofPred_eq, not_and, not_or, not_le] at hnot
    exact hnot hsS
  have hsub : Icc 0 se ⊆ Icc 0 S := Icc_subset_Icc le_rfl hseS
  refine ⟨se, hsepos, a, b, τ, ha0, hb0, hτ0, ca.mono hsub, cb.mono hsub, cτ.mono hsub, ?_,
    amono.mono hsub, hregse, ?_⟩
  · intro s hs; exact hder s ⟨hs.1, lt_of_lt_of_le hs.2 hseS⟩
  · have := hseE.2
    simpa only [mem_preimage, mem_ofPred_eq] using this

end

theorem g2_eq {r a b : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2) (hb : 1 / 2 ≤ b) (hb1 : b ≤ 1) :
    g2 r (a, b) = -(b - a) * r * b := by
  unfold g2; rw [clamp_of_mem ⟨by linarith, hb1⟩, clamp_of_mem ⟨ha, by linarith⟩]

theorem g3_eq {a b : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2) : g3 (a, b) = 1 / 2 - a := by
  unfold g3; rw [clamp_of_mem ⟨ha, by linarith⟩]

section
variable {dens : ℝ → ℝ} (hd : IsRegularDensity dens)
include hd

theorem g1_eq {r a b : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2) (hb : 1 / 2 ≤ b) (hb1 : b ≤ 1) :
    g1 dens r (a, b) =
      (cdfOf (densExt dens) a + 1 - cdfOf (densExt dens) b) * r * b / densExt dens a := by
  unfold g1; rw [clamp_of_mem ⟨by linarith, hb1⟩, clamp_of_mem ⟨ha, by linarith⟩]

theorem G_continuous : Continuous (fun u => ∫ y in (0 : ℝ)..u, y * densExt dens y) :=
  continuous_iff_continuousAt.2 fun x => (G_hasDerivAt hd x).continuousAt

/-- The conserved quantity of the time-changed system. -/
theorem conserved {r se : ℝ} {a b : ℝ → ℝ} (hse : 0 < se) (ha0 : a 0 = 0) (hb0 : b 0 = 1)
    (ca : ContinuousOn a (Icc 0 se)) (cb : ContinuousOn b (Icc 0 se))
    (hder : ∀ s ∈ Ioo 0 se, HasDerivAt a (g1 dens r (a s, b s)) s ∧
      HasDerivAt b (g2 r (a s, b s)) s)
    (hin : ∀ s ∈ Ioo 0 se, 0 ≤ a s ∧ a s < 1 / 2 ∧ 1 / 2 ≤ b s ∧ b s ≤ 1) :
    (∫ y in (0 : ℝ)..(a se), y * densExt dens y) + (∫ y in (0 : ℝ)..1, y * densExt dens y) -
      (∫ y in (0 : ℝ)..(b se), y * densExt dens y) -
      b se * (cdfOf (densExt dens) (a se) + 1 - cdfOf (densExt dens) (b se)) = 0 := by
  set G : ℝ → ℝ := fun u => ∫ y in (0 : ℝ)..u, y * densExt dens y with hG
  set Mt := cdfOf (densExt dens) with hMt
  set Q : ℝ → ℝ := fun s => G (a s) + G 1 - G (b s) - b s * (Mt (a s) + 1 - Mt (b s)) with hQ
  have cG := G_continuous hd
  have cM := Mt_continuous hd
  have cQ : ContinuousOn Q (Icc 0 se) := by
    refine ((((cG.comp_continuousOn ca).add continuousOn_const).sub (cG.comp_continuousOn cb)).sub
      (cb.mul (((cM.comp_continuousOn ca).add continuousOn_const).sub
        (cM.comp_continuousOn cb))))
  have hQd : ∀ s ∈ Ioo 0 se, HasDerivAt Q 0 s := by
    intro s hs
    obtain ⟨ha, hb⟩ := hder s hs
    obtain ⟨h1, h2, h3, h4⟩ := hin s hs
    have dGa := (G_hasDerivAt hd (a s)).comp s ha
    have dGb := (G_hasDerivAt hd (b s)).comp s hb
    have dMa := (Mt_hasDerivAt hd (a s)).comp s ha
    have dMb := (Mt_hasDerivAt hd (b s)).comp s hb
    have hQ' := ((dGa.add_const (G 1)).sub dGb).sub (hb.mul ((dMa.add_const 1).sub dMb))
    refine hQ'.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
    rw [g1_eq hd h1 h2.le h3 h4, g2_eq h1 h2.le h3 h4]
    have hD := (densExt_pos hd (a s)).ne'
    field_simp
    ring
  have hmono : MonotoneOn Q (Icc 0 se) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 se) cQ
      (fun x hx => by rw [interior_Icc] at hx ⊢; exact (hQd x hx).hasDerivWithinAt)
      (fun _ _ => le_refl (0 : ℝ))
  have hanti : AntitoneOn Q (Icc 0 se) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 se) cQ
      (fun x hx => by rw [interior_Icc] at hx ⊢; exact (hQd x hx).hasDerivWithinAt)
      (fun _ _ => le_refl (0 : ℝ))
  have h0 : (0 : ℝ) ∈ Icc 0 se := ⟨le_rfl, hse.le⟩
  have h1 : se ∈ Icc 0 se := ⟨hse.le, le_rfl⟩
  have e1 := hmono h0 h1 hse.le
  have e2 := hanti h0 h1 hse.le
  have hQ0 : Q 0 = 0 := by
    simp only [hQ, ha0, hb0, hG, intervalIntegral.integral_same, hMt, Mt_zero hd, Mt_one hd]
    ring
  have : Q se = 0 := by linarith
  simpa only [hQ, hG, hMt] using this

theorem bound_of_conserved {m : ℝ} (hm : 1 / 2 ≤ m) (hm1 : m ≤ 1)
    (hQ : (∫ y in (0 : ℝ)..(1 / 2), y * densExt dens y) + (∫ y in (0 : ℝ)..1, y * densExt dens y) -
      (∫ y in (0 : ℝ)..m, y * densExt dens y) -
      m * (cdfOf (densExt dens) (1 / 2) + 1 - cdfOf (densExt dens) m) = 0) :
    m ≤ (1 + ∫ y in (0 : ℝ)..(1 / 2), y * densExt dens y) / (1 + cdfOf (densExt dens) (1 / 2)) := by
  have hc := densExt_cont hd
  have hcG : Continuous fun y => y * densExt dens y := continuous_id.mul hc
  have e1 : (∫ y in (0 : ℝ)..1, y * densExt dens y) - (∫ y in (0 : ℝ)..m, y * densExt dens y) =
      ∫ y in m..1, y * densExt dens y :=
    intervalIntegral.integral_interval_sub_left (hcG.intervalIntegrable _ _)
      (hcG.intervalIntegrable _ _)
  have e2 : cdfOf (densExt dens) 1 - cdfOf (densExt dens) m = ∫ y in m..1, densExt dens y := by
    unfold cdfOf
    exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have e3 : (∫ y in m..1, y * densExt dens y) ≤ ∫ y in m..1, densExt dens y := by
    refine intervalIntegral.integral_mono_on hm1 (hcG.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun y hy => ?_
    have := densExt_pos hd y
    nlinarith [hy.2]
  have hMm : 0 ≤ cdfOf (densExt dens) m := by
    rw [← Mt_zero hd]; exact Mt_mono hd (by linarith)
  have hMh : 0 ≤ cdfOf (densExt dens) (1 / 2) := by
    rw [← Mt_zero hd]; exact Mt_mono hd (by norm_num)
  rw [Mt_one hd] at e2
  rw [le_div_iff₀ (by linarith)]
  have : 0 ≤ (1 - m) * cdfOf (densExt dens) m := mul_nonneg (by linarith) hMm
  nlinarith

theorem half_le_bound :
    1 / 2 ≤ (1 + ∫ y in (0 : ℝ)..(1 / 2), y * densExt dens y) / (1 + cdfOf (densExt dens) (1 / 2)) := by
  have hG : 0 ≤ ∫ y in (0 : ℝ)..(1 / 2), y * densExt dens y :=
    intervalIntegral.integral_nonneg (by norm_num) fun y hy =>
      mul_nonneg hy.1 (densExt_pos hd y).le
  have hMh : 0 ≤ cdfOf (densExt dens) (1 / 2) := by
    rw [← Mt_zero hd]; exact Mt_mono hd (by norm_num)
  have hM1 : cdfOf (densExt dens) (1 / 2) ≤ 1 :=
    (Mt_mono hd (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (Mt_one hd).le
  rw [le_div_iff₀ (by linarith)]
  nlinarith

end

end THRAux

theorem solution (r θlow : ℝ) (dens : ℝ → ℝ) (hr : 0 < r) (hθ : θlow ∈ Ico (0 : ℝ) 1)
    (hdens : IsRegularDensity dens) :
    ∃ Tstar : ℝ, 0 < Tstar ∧
      ∃ θstar ∈ Icc (1 / 2 : ℝ)
          ((1 + ∫ θ in Iio (1 / 2 : ℝ), θ ∂(priorOf dens)) / (1 + cdfOf dens (1 / 2))),
        ∃ α β : ℝ → ℝ, IsODE2Solution dens r Tstar (max θlow θstar) α β ∧
          (max θlow θstar = θlow ∨ α 0 = 1 / 2 ∨ max θlow θstar = 1 / 2) := by
  set m0 := max θlow (1 / 2) with hm0def
  have hm0 : 1 / 2 ≤ m0 := le_max_right _ _
  have hm1 : m0 < 1 := max_lt hθ.2 (by norm_num)
  obtain ⟨se, hse, a, b, τ, ha0, hb0, hτ0, ca, cb, cτ, hder, amono, hreg, hexit⟩ :=
    THRAux.phaseA hdens hr hm0 hm1
  have ha_nonneg : ∀ s ∈ Icc 0 se, 0 ≤ a s := fun s hs => by
    rw [← ha0]; exact amono ⟨le_rfl, hse.le⟩ hs hs.1
  have ha_le : ∀ s ∈ Icc 0 se, a s ≤ 1 / 2 := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]; exact THRAux.le_at_end a se se (1 / 2) ca hse le_rfl (fun x hx => (hreg x hx).2.le)
    · exact (hreg s ⟨hs.1, h⟩).2.le
  have banti : AntitoneOn b (Icc 0 se) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 se) cb
      (f' := fun x => THRAux.g2 r (a x, b x)) ?_ ?_
    · intro x hx; rw [interior_Icc] at hx ⊢; exact (hder x hx).2.1.hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have := hreg x ⟨hx.1.le, hx.2⟩
      exact THRAux.g2_nonpos hr (ha_nonneg x ⟨hx.1.le, hx.2.le⟩) (ha_le x ⟨hx.1.le, hx.2.le⟩)
        (by linarith [this.1])
  have hb_le1 : ∀ s ∈ Icc 0 se, b s ≤ 1 := fun s hs => by
    rw [← hb0]; exact banti ⟨le_rfl, hse.le⟩ hs hs.1
  have hb_ge : ∀ s ∈ Icc 0 se, m0 ≤ b s := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]
      have := THRAux.le_at_end (fun x => -b x) se se (-m0) cb.neg hse le_rfl
        (fun x hx => by simp only [neg_le_neg_iff]; exact (hreg x hx).1.le)
      linarith
    · exact (hreg s ⟨hs.1, h⟩).1.le
  have hτmono : StrictMonoOn τ (Icc 0 se) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 se) cτ
      (f' := fun x => THRAux.g3 (a x, b x)) ?_ ?_
    · intro x hx; rw [interior_Icc] at hx ⊢; exact (hder x hx).2.2.hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [THRAux.g3_eq (ha_nonneg x ⟨hx.1.le, hx.2.le⟩) (ha_le x ⟨hx.1.le, hx.2.le⟩)]
      linarith [(hreg x ⟨hx.1.le, hx.2⟩).2]
  obtain ⟨σ, hσ, hσ0, hσT, hσmono, hσc, hσioo, hσd⟩ :=
    THRAux.inv_exists τ se hse cτ hτmono hτ0
  set T := τ se with hTdef
  have hT : 0 < T := by
    rw [hTdef, ← hτ0]; exact hτmono ⟨le_rfl, hse.le⟩ ⟨hse.le, le_rfl⟩ hse
  have hrefl : ∀ t ∈ Icc 0 T, T - t ∈ Icc 0 T := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hmaps : ∀ t ∈ Icc 0 T, σ (T - t) ∈ Icc 0 se := fun t ht => (hσ (T - t) (hrefl t ht)).1
  have hODE : ∀ β0, b se = β0 →
      IsODE2Solution dens r T β0 (fun t => a (σ (T - t))) (fun t => b (σ (T - t))) := by
    intro β0 hβ0
    have hinner : ContinuousOn (fun t => σ (T - t)) (Icc 0 T) :=
      hσc.comp (continuousOn_const.sub continuousOn_id) (fun t ht => hrefl t ht)
    refine ⟨ca.comp hinner (fun t ht => hmaps t ht), cb.comp hinner (fun t ht => hmaps t ht),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t1 h1 t2 h2 h12
      exact amono (hmaps t2 h2) (hmaps t1 h1)
        (hσmono.monotoneOn (hrefl t2 h2) (hrefl t1 h1) (by linarith))
    · intro t1 h1 t2 h2 h12
      exact banti (hmaps t2 h2) (hmaps t1 h1)
        (hσmono.monotoneOn (hrefl t2 h2) (hrefl t1 h1) (by linarith))
    · intro t ht
      exact ⟨ha_le _ (hmaps t ht), by linarith [hb_ge _ (hmaps t ht)]⟩
    · intro t ht
      have hu : T - t ∈ Ioo 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hs := hσioo _ hu
      set s := σ (T - t) with hsdef
      obtain ⟨ha', hb', hτ'⟩ := hder s hs
      have hregs := hreg s ⟨hs.1.le, hs.2⟩
      have hsI : s ∈ Icc 0 se := ⟨hs.1.le, hs.2.le⟩
      have h1 := ha_nonneg s hsI
      have h2 := hregs.2
      have h3 : 1 / 2 ≤ b s := by linarith [hb_ge s hsI]
      have h4 := hb_le1 s hsI
      have hg3 : THRAux.g3 (a s, b s) = 1 / 2 - a s := THRAux.g3_eq h1 h2.le
      have hne : THRAux.g3 (a s, b s) ≠ 0 := by rw [hg3]; linarith
      have hσ' := hσd (T - t) hu _ hne hτ'
      have hlin : HasDerivAt (fun t => T - t) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub T
      have hcomp : HasDerivAt (fun t => σ (T - t)) ((THRAux.g3 (a s, b s))⁻¹ * -1) t :=
        hσ'.comp t hlin
      have hα := ha'.comp t hcomp
      have hβ := hb'.comp t hcomp
      have hamem : a s ∈ Icc (0 : ℝ) 1 := ⟨h1, by linarith⟩
      have hbmem : b s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h4⟩
      have hD := (THRAux.densExt_pos hdens (a s)).ne'
      have hh : (1 / 2 : ℝ) - a s ≠ 0 := by linarith
      refine ⟨h2, hα.congr_deriv ?_, hβ.congr_deriv ?_⟩
      · show _ = alphaRHS dens r (a s) (b s)
        rw [THRAux.g1_eq hdens h1 h2.le h3 h4, hg3, THRAux.Mt_eq hdens hamem,
          THRAux.Mt_eq hdens hbmem, THRAux.densExt_of_mem hdens hamem]
        unfold alphaRHS
        rw [THRAux.densExt_of_mem hdens hamem] at hD
        field_simp
      · show _ = betaRHS r (a s) (b s)
        rw [THRAux.g2_eq h1 h2.le h3 h4, hg3]
        unfold betaRHS
        field_simp
    · show a (σ (T - T)) = 0
      rw [sub_self, hσ0, ha0]
    · show b (σ (T - T)) = 1
      rw [sub_self, hσ0, hb0]
    · show b (σ (T - 0)) = β0
      rw [sub_zero, hσT, hβ0]
  have hseI : se ∈ Icc 0 se := ⟨hse.le, le_rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [THRAux.prior_integral hdens, ← THRAux.Mt_eq hdens hhalf]
  by_cases hcase : b se ≤ m0
  · have hbse : b se = m0 := le_antisymm hcase (hb_ge se hseI)
    refine ⟨T, hT, 1 / 2, ⟨le_rfl, THRAux.half_le_bound hdens⟩, _, _,
      hODE _ (by rw [hbse]), ?_⟩
    rcases le_total θlow (1 / 2) with h | h
    · right; right; exact max_eq_right h
    · left; exact max_eq_left h
  · have hase : a se = 1 / 2 := by
      rcases hexit with h | h
      · exact absurd h hcase
      · exact le_antisymm (ha_le se hseI) h
    push Not at hcase
    have hθm : θlow ≤ m0 := le_max_left _ _
    have hmax : max θlow (b se) = b se := max_eq_right (by linarith)
    have hQ := THRAux.conserved hdens hse ha0 hb0 ca cb
      (fun s hs => ⟨(hder s hs).1, (hder s hs).2.1⟩)
      (fun s hs => ⟨ha_nonneg s ⟨hs.1.le, hs.2.le⟩, (hreg s ⟨hs.1.le, hs.2⟩).2,
        by linarith [hb_ge s ⟨hs.1.le, hs.2.le⟩], hb_le1 s ⟨hs.1.le, hs.2.le⟩⟩)
    rw [hase] at hQ
    refine ⟨T, hT, b se, ⟨by linarith, THRAux.bound_of_conserved hdens (by linarith)
      (hb_le1 se hseI) hQ⟩, _, _, hODE _ hmax.symm, ?_⟩
    right; left
    show a (σ (T - 0)) = 1 / 2
    rw [sub_zero, hσT, hase]
