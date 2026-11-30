-- Prove2me | solution 1 for PeskirShiryaev.Maximality.maximality_principle
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:58:32.907325+00:00
-- url     : https://prove2.me/submissions/e4198003-881a-4d5b-81af-923c05c1bcec

import Definitions.hex_90.hex_8c.Def_PeskirShiryaev_Maximality_Stopping
import Definitions.hex_64.hex_9e.Def_KLSModular_BrownianMotion_Gaussian_BrownianMotion

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PSDisproof
open PeskirShiryaev.Maximality

noncomputable def pEx : Coefficients where
  drift := fun _ => 1
  volatility := fun _ => 1
  cost := fun y => Real.exp (-y)
  drift_continuous := continuous_const
  volatility_continuous := continuous_const
  volatility_pos := fun _ => one_pos
  cost_continuous := by fun_prop
  cost_pos := fun y => Real.exp_pos _

structure GoodBM {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  bm : IsBrownianReal B P
  meas : ∀ t, Measurable (B t)
  cont : ∀ ω, Continuous (fun t => B t ω)
  zero : ∀ ω, B 0 ω = 0

def Xd {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := fun t ω => (t : ℝ) + B t ω

noncomputable def tauEx {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ n : ℕ, if 1 ≤ n ∧ Real.exp ((Xd B 1 ω - 1) ^ 2) ≤ Xd B (n : ℝ≥0) ω then (n : ℝ≥0∞) else ⊤

end PSDisproof

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PSDisproof
open PeskirShiryaev.Maximality

theorem A_scaleDensity (y : ℝ) : scaleDensity pEx y = Real.exp (-(2 * y)) := by
  unfold scaleDensity
  simp [pEx]
  ring_nf

theorem A_scale (x : ℝ) : scale pEx x = (1 - Real.exp (-(2 * x))) / 2 := by
  unfold scale
  simp_rw [A_scaleDensity]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -Real.exp (-(2 * y)) / 2)]
  · simp; ring
  · intro y _
    have h1 : HasDerivAt (fun y : ℝ => -(2 * y)) (-(2 * 1)) y :=
      ((hasDerivAt_id' y).const_mul (2 : ℝ)).fun_neg
    have h3 := (h1.exp.fun_neg).div_const 2
    exact h3.congr_deriv (by ring)
  · exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-(2 * y))).intervalIntegrable _ _

theorem A_key (s y : ℝ) (hy : y < s) : 1 < odeRhs pEx s y * Real.exp (-y) := by
  unfold odeRhs
  rw [A_scaleDensity, A_scale, A_scale]
  simp only [pEx]
  have h1 : Real.exp (-(2 * s)) < Real.exp (-(2 * y)) := Real.exp_lt_exp.2 (by linarith)
  have hpos : 0 < Real.exp (-y) := Real.exp_pos _
  have heq : (1 : ℝ) ^ 2 * Real.exp (-(2 * y)) /
      (2 * Real.exp (-y) * ((1 - Real.exp (-(2 * s))) / 2 - (1 - Real.exp (-(2 * y))) / 2)) *
      Real.exp (-y) = Real.exp (-(2 * y)) / (Real.exp (-(2 * y)) - Real.exp (-(2 * s))) := by
    have : Real.exp (-(2 * y)) - Real.exp (-(2 * s)) ≠ 0 := by linarith
    rw [div_mul_eq_mul_div, div_eq_div_iff (by
      have : (1 - Real.exp (-(2 * s))) / 2 - (1 - Real.exp (-(2 * y))) / 2 ≠ 0 := by
        intro h; apply this; linarith
      positivity) this]
    ring
  rw [heq, one_lt_div (by linarith)]
  linarith [Real.exp_pos (-(2 * s))]

theorem no_admissible (g : ℝ → ℝ) : ¬ AdmissibleBoundary pEx g := by
  rintro ⟨-, hg⟩
  set φ : ℝ → ℝ := fun s => Real.exp (-g s) + s with hφ
  have hd : ∀ s, HasDerivAt φ (-(odeRhs pEx s (g s) * Real.exp (-g s)) + 1) s := by
    intro s
    have h2 : HasDerivAt (fun s => -g s) (-odeRhs pEx s (g s)) s := (hg s).2.fun_neg
    show HasDerivAt (fun s => Real.exp (-g s) + s) _ s
    exact (h2.exp.add (hasDerivAt_id' s)).congr_deriv (by ring)
  have hanti : Antitone φ := by
    apply antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv]
    linarith [A_key s (g s) (hg s).1]
  have h0 : φ (φ 0) ≤ φ 0 := hanti (by simp only [hφ]; linarith [Real.exp_pos (-g 0)])
  simp only [hφ] at h0
  linarith [Real.exp_pos (-g (Real.exp (-g 0) + 0))]

end PSDisproof

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PSDisproof
open PeskirShiryaev.Maximality

universe u

theorem B_cont_of_holder {Y : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ}
    (hH : ∀ ω t (β : ℝ≥0) (_ : 0 < β) (_ : β < ⨆ n : ℕ, (((n + 2 : ℕ) : ℝ) - 1) / (2 * (n + 2 : ℕ))),
        ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U) (ω : ℝ≥0 → ℝ) :
    Continuous (fun t => Y t ω) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hb : BddAbove (Set.range fun n : ℕ => (((n + 2 : ℕ) : ℝ) - 1) / (2 * (n + 2 : ℕ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [div_le_one (by positivity)]
    push_cast; linarith
  have hβ : ((1/5 : ℝ≥0) : ℝ) < ⨆ n : ℕ, (((n + 2 : ℕ) : ℝ) - 1) / (2 * (n + 2 : ℕ)) := by
    refine lt_of_lt_of_le ?_ (le_ciSup hb 0)
    norm_num
  obtain ⟨U, hU, C, hHU⟩ := hH ω t (1/5) (by norm_num) hβ
  exact (hHU.continuousOn (by norm_num)).continuousAt hU

theorem B_good0 : ∃ B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ, GoodBM gaussianLimit B := by
  have h0 := isPreBrownianReal_preBrownian
  obtain ⟨Y, hYm, hYae, hYH⟩ := h0.exists_continuous_modification
  have hYc := B_cont_of_holder hYH
  refine ⟨fun t ω => Y t ω - Y 0 ω, ⟨inferInstance, ⟨h0.congr fun t => ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · filter_upwards [hYae t, hYae 0, h0.eval_zero_ae_eq_zero] with ω h1 h2 h3
    simp [h1, h2, h3]
  · exact ae_of_all _ fun ω => (hYc ω).sub continuous_const
  · exact fun t => (hYm t).sub (hYm 0)
  · exact fun ω => (hYc ω).sub continuous_const
  · intro ω; simp

theorem exists_goodBM : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ), GoodBM P B := by
  obtain ⟨B, hB⟩ := B_good0
  have hP := hB.prob
  have hdown : HasLaw (ULift.down : ULift.{u} (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ)) gaussianLimit
      (gaussianLimit.map ULift.up) := by
    refine ⟨measurable_down.aemeasurable, ?_⟩
    rw [Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  refine ⟨ULift.{u} (ℝ≥0 → ℝ), inferInstance, gaussianLimit.map ULift.up,
    fun t ω => B t ω.down, ⟨Measure.isProbabilityMeasure_map measurable_up.aemeasurable, ⟨⟨fun I => ?_⟩, ?_⟩,
    fun t => (hB.meas t).comp measurable_down, fun ω => hB.cont ω.down, fun ω => hB.zero ω.down⟩⟩
  · exact (hB.bm.hasLaw I).comp hdown
  · exact ae_of_all _ fun ω => hB.cont ω.down

end PSDisproof

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PSDisproof
open PeskirShiryaev.Maximality

noncomputable def C_filt {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ)
    (hB : ∀ t, Measurable (B t)) : Filtration ℝ≥0 ‹MeasurableSpace Ω› where
  seq s := ⨆ r ≤ s, MeasurableSpace.comap (B r) inferInstance
  mono' _ _ hij := biSup_mono fun _ h => le_trans h hij
  le' _ := iSup₂_le fun r _ => (hB r).comap_le

lemma C_B_adapted {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ)
    (hB : ∀ t, Measurable (B t)) (t : ℝ≥0) : Measurable[C_filt B hB t] (B t) := by
  intro s hs
  refine le_iSup₂ (f := fun r (_ : r ≤ t) => MeasurableSpace.comap (B r) inferInstance) t le_rfl
    _ ⟨s, hs, rfl⟩

lemma C_itoSum {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (hz : ∀ ω, B 0 ω = 0) (t : ℝ≥0) (n : ℕ) :
    itoSum pEx.volatility (Xd B) B t n = B t := by
  funext ω
  simp only [itoSum, pEx, one_mul]
  rw [Finset.sum_range_sub (fun k : ℕ => B (t * (k : ℝ≥0) / (2 ^ n : ℝ≥0)) ω)]
  have h2 : ((2 ^ n : ℕ) : ℝ≥0) = (2 ^ n : ℝ≥0) := by push_cast; rfl
  have hne : (2 ^ n : ℝ≥0) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [h2, Nat.cast_zero, mul_zero, zero_div, hz, sub_zero]
  rw [mul_div_assoc, div_self hne, mul_one]

theorem diffusion_Xd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (h : GoodBM P B) : Diffusion pEx P (Xd B) 0 := by
  have hP := h.prob
  refine ⟨hP, fun t => measurable_const.add (h.meas t), fun ω => ?_, ?_, ?_⟩
  · exact (NNReal.continuous_coe).add (h.cont ω)
  · exact Filter.Eventually.of_forall fun ω => by simp [Xd, h.zero ω]
  refine ⟨C_filt B h.meas, B, fun t => measurable_const.add (C_B_adapted B h.meas t),
    C_B_adapted B h.meas, h.bm, ?_, ?_⟩
  · intro s t hst
    have hI := (h.bm.toIsPreBrownianReal.indepFun_shift s)
    rw [IndepFun_iff_Indep] at hI
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_) ?_
    · refine Measurable.comap_le ?_
      have hm := (measurable_pi_apply (t - s)).comp
        (comap_measurable (m := (MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → ℝ)))
          (fun ω u => B (s + u) ω - B s ω))
      convert hm using 2 with ω
      simp [add_tsub_cancel_of_le hst]
    · refine iSup₂_le fun r hr => Measurable.comap_le ?_
      exact (measurable_pi_apply (⟨r, hr⟩ : Set.Iic s)).comp
        (comap_measurable (m := (MeasurableSpace.pi : MeasurableSpace (Set.Iic s → ℝ)))
          (fun ω (u : Set.Iic s) => B u ω))
  · intro t
    have hg : (fun ω => Xd B t ω - 0 - ∫ r in (0 : ℝ)..(t : ℝ), pEx.drift (Xd B r.toNNReal ω))
        = B t := by
      funext ω
      simp [pEx, Xd]
    rw [hg]
    rw [show itoSum pEx.volatility (Xd B) B t = fun _ => B t from funext (C_itoSum B h.zero t)]
    intro ε hε
    have hempty : {x | ε ≤ edist (B t x) (B t x)} = ∅ := by
      ext x
      simp only [edist_self, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hε
    simp only [hempty, measure_empty]
    exact tendsto_const_nhds

end PSDisproof

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PSDisproof
open PeskirShiryaev.Maximality

namespace E_LLN

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def exc (X : ℝ≥0 → Ω → ℝ) (F : Finset ℝ≥0) (ε : ℝ) : Set Ω := {ω | ∃ s : F, ε < |F.restrict (X · ω) s|}

theorem exc_eq {X Y : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (hY : IsPreBrownianReal Y P)
    (F : Finset ℝ≥0) (ε : ℝ) : P (exc X F ε) = P (exc Y F ε) := by
  have hm : MeasurableSet {f : F → ℝ | ∃ s : F, ε < |f s|} := by
    have : {f : F → ℝ | ∃ s : F, ε < |f s|} = ⋃ s : F, {f | ε < |f s|} := by ext; simp
    rw [this]
    exact MeasurableSet.iUnion fun s => measurableSet_lt measurable_const (measurable_pi_apply s).abs
  have h1 := (hX.hasLaw F).measure_eq hm
  have h2 := (hY.hasLaw F).measure_eq hm
  unfold exc
  rw [h1, h2]

theorem exc_null {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (F : Finset ℝ≥0) (ε : ℝ) :
    NullMeasurableSet (exc X F ε) P := by
  have : exc X F ε = ⋃ s : F, {ω | ε < |X s ω|} := by ext; simp [exc]
  rw [this]
  exact NullMeasurableSet.iUnion fun s =>
    nullMeasurableSet_lt aemeasurable_const (hX.aemeasurable s).abs

noncomputable def Fin_ (q : ℕ → ℚ) (δ : ℝ≥0) (n : ℕ) : Finset ℝ≥0 :=
  ((Finset.range n).image (fun k => ((q k : ℝ)).toNNReal)).filter (fun s => 0 < s ∧ s < δ)

theorem Fin_mono (q : ℕ → ℚ) (δ : ℝ≥0) : Monotone (Fin_ q δ) := by
  intro n m hnm
  unfold Fin_
  apply Finset.filter_subset_filter
  apply Finset.image_subset_image
  exact Finset.range_subset_range.mpr hnm

theorem Fin_anti (q : ℕ → ℚ) (n : ℕ) {δ δ' : ℝ≥0} (h : δ ≤ δ') : Fin_ q δ n ⊆ Fin_ q δ' n := by
  intro s hs
  simp only [Fin_, Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, hs.2.1, lt_of_lt_of_le hs.2.2 h⟩

def excD (X : ℝ≥0 → Ω → ℝ) (q : ℕ → ℚ) (δ : ℝ≥0) (ε : ℝ) : Set Ω := ⋃ n, exc X (Fin_ q δ n) ε

theorem exc_mono {X : ℝ≥0 → Ω → ℝ} {F G : Finset ℝ≥0} (h : F ⊆ G) (ε : ℝ) :
    exc X F ε ⊆ exc X G ε := by
  rintro ω ⟨⟨s, hs⟩, h1⟩
  exact ⟨⟨s, h hs⟩, h1⟩

theorem excD_eq {X Y : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (hY : IsPreBrownianReal Y P)
    (q : ℕ → ℚ) (δ : ℝ≥0) (ε : ℝ) : P (excD X q δ ε) = P (excD Y q δ ε) := by
  unfold excD
  have mX : Monotone fun n => exc X (Fin_ q δ n) ε := fun n m h => exc_mono (Fin_mono q δ h) ε
  have mY : Monotone fun n => exc Y (Fin_ q δ n) ε := fun n m h => exc_mono (Fin_mono q δ h) ε
  rw [mX.measure_iUnion, mY.measure_iUnion]
  simp_rw [exc_eq hX hY]

theorem excD_null {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (q : ℕ → ℚ) (δ : ℝ≥0) (ε : ℝ) :
    NullMeasurableSet (excD X q δ ε) P :=
  NullMeasurableSet.iUnion fun n => exc_null hX _ ε

theorem excD_anti {X : ℝ≥0 → Ω → ℝ} (q : ℕ → ℚ) (ε : ℝ) {δ δ' : ℝ≥0} (h : δ ≤ δ') :
    excD X q δ ε ⊆ excD X q δ' ε :=
  Set.iUnion_mono fun n => exc_mono (Fin_anti q n h) ε

theorem iInter_excD_null {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (q : ℕ → ℚ) {ε : ℝ}
    (hε : 0 < ε) : P (⋂ n : ℕ, excD B q (1 / (n + 1)) ε) = 0 := by
  apply measure_mono_null _ (measure_eq_zero_iff_ae_notMem.mpr ?_)
  · exact {ω | ¬ Tendsto (B · ω) (𝓝 0) (𝓝 0)}
  · intro ω hω
    simp only [Set.mem_setOf_eq]
    intro hT
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ≥0), |B s ω| < ε := by
      have := hT.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
      filter_upwards [this] with s hs
      simpa [Real.dist_eq] using hs
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨η, hη, hball⟩ := hev
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    have hmem := Set.mem_iInter.mp hω n
    obtain ⟨k, ⟨⟨s, hs⟩, hgt⟩⟩ := Set.mem_iUnion.mp hmem
    simp only [Fin_, Finset.mem_filter] at hs
    have hs2 : (s : ℝ) < 1 / (n + 1) := by
      have := hs.2.2
      have h' : ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; ring
      rw [← h']; exact_mod_cast this
    have hd : dist s 0 < η := by
      rw [NNReal.dist_eq]; simp only [NNReal.coe_zero, sub_zero]
      rw [abs_of_nonneg (NNReal.coe_nonneg s)]
      linarith
    have := hball hd
    simp only [Finset.restrict] at hgt
    linarith
  · filter_upwards [hB.tendsto_nhds_zero] with ω hω
    simpa using hω

theorem coe_inv_succ (n : ℕ) : ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by
  push_cast; ring

end E_LLN

open E_LLN

theorem E_bm_lln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => B t ω / t) atTop (𝓝 0) := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  set W : ℝ≥0 → Ω → ℝ := fun t ω => (t : ℝ) * B (1 / t) ω with hWdef
  have hW : IsPreBrownianReal W P := hB.toIsPreBrownianReal.inv

  have hnull : ∀ m : ℕ, P (⋂ n : ℕ, excD W q (1 / (n + 1)) (1 / ((m : ℝ) + 1))) = 0 := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1) with hε
    have hεpos : 0 < ε := by positivity
    have hanti : Antitone fun n : ℕ => excD B q (1 / ((n : ℝ≥0) + 1)) ε := by
      intro n k hnk
      apply excD_anti
      gcongr
    have hB0 := iInter_excD_null hB q hεpos
    have hinf : P (⋂ n : ℕ, excD B q (1 / ((n : ℝ≥0) + 1)) ε) =
        ⨅ n : ℕ, P (excD B q (1 / ((n : ℝ≥0) + 1)) ε) :=
      hanti.measure_iInter (fun n => excD_null hB.toIsPreBrownianReal q _ ε)
        ⟨0, measure_ne_top _ _⟩
    apply le_antisymm _ (zero_le)
    rw [← hB0, hinf]
    refine le_iInf fun n => ?_
    rw [← excD_eq hW hB.toIsPreBrownianReal q _ ε]
    exact measure_mono (Set.iInter_subset _ n)
  have hgood : ∀ᵐ ω ∂P, ∀ m : ℕ, ω ∉ ⋂ n : ℕ, excD W q (1 / (n + 1)) (1 / ((m : ℝ) + 1)) :=
    ae_all_iff.mpr fun m => measure_eq_zero_iff_ae_notMem.mp (hnull m)
  filter_upwards [hgood, hB.cont] with ω hω hcont
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hωm := hω m
  rw [Set.mem_iInter, not_forall] at hωm
  obtain ⟨n, hn⟩ := hωm

  have hbound : ∀ s : ℝ≥0, 0 < s → (s : ℝ) < 1 / ((n : ℝ) + 1) →
      |W s ω| ≤ 1 / ((m : ℝ) + 1) := by
    intro s hs hsδ
    by_contra hgt
    push Not at hgt
    have hcW : ContinuousAt (fun s' : ℝ≥0 => |W s' ω|) s := by
      have h1 : ContinuousAt (fun s' : ℝ≥0 => s'⁻¹) s := continuousAt_inv₀ hs.ne'
      have h2 : ContinuousAt (fun s' : ℝ≥0 => B (1 / s') ω) s := by
        simp_rw [one_div]
        exact hcont.continuousAt.comp h1
      exact ((NNReal.continuous_coe.continuousAt).mul h2).abs
    have hev := hcW.eventually (lt_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨η, hη, hball⟩ := hev
    have hlt : (s : ℝ) < min ((s : ℝ) + η) (1 / ((n : ℝ) + 1)) := lt_min (by linarith) hsδ
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    obtain ⟨k, hk⟩ := hq r
    set s' : ℝ≥0 := ((r : ℝ)).toNNReal with hs'
    have hrpos : (0 : ℝ) < r := lt_of_le_of_lt (NNReal.coe_nonneg s) hr1
    have hs'r : (s' : ℝ) = r := Real.coe_toNNReal _ hrpos.le
    have hd : dist s' s < η := by
      rw [NNReal.dist_eq, hs'r, abs_of_pos (by linarith)]
      have := min_le_left ((s : ℝ) + η) (1 / ((n : ℝ) + 1))
      linarith
    have hW' := hball hd
    apply hn
    refine Set.mem_iUnion.mpr ⟨k + 1, ⟨⟨s', ?_⟩, ?_⟩⟩
    · simp only [Fin_, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      refine ⟨⟨k, by omega, by rw [hk]⟩, ?_, ?_⟩
      · rw [hs']; exact Real.toNNReal_pos.mpr hrpos
      · rw [← NNReal.coe_lt_coe, hs'r, coe_inv_succ]
        have := min_le_right ((s : ℝ) + η) (1 / ((n : ℝ) + 1))
        linarith
    · simpa [Finset.restrict] using hW'
  refine ⟨((n : ℝ≥0) + 2), fun t ht => ?_⟩
  have htpos : (0 : ℝ) < t := by
    have : (2 : ℝ≥0) ≤ t := le_trans (by simp) ht
    have : (2 : ℝ) ≤ t := by exact_mod_cast this
    linarith
  have htn : (n : ℝ) + 2 ≤ t := by exact_mod_cast ht
  have hs0 : (0 : ℝ≥0) < 1 / t := by
    have : (0 : ℝ≥0) < t := by exact_mod_cast htpos
    positivity
  have hsδ : ((1 / t : ℝ≥0) : ℝ) < 1 / ((n : ℝ) + 1) := by
    rw [NNReal.coe_div, NNReal.coe_one]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have := hbound (1 / t) hs0 hsδ
  have hWt : W (1 / t) ω = B t ω / t := by
    simp only [hWdef, one_div_one_div, NNReal.coe_div, NNReal.coe_one]
    field_simp
  rw [hWt] at this
  rw [Real.dist_eq, sub_zero]
  linarith

theorem E_tau_le_iff {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    tauEx B ω ≤ (t : ℝ≥0∞) ↔ ∃ n : ℕ, (1 ≤ n ∧ Real.exp ((Xd B 1 ω - 1) ^ 2) ≤ Xd B (n : ℝ≥0) ω)
      ∧ (n : ℝ) ≤ t := by
  constructor
  · intro hle
    by_contra hne
    push Not at hne
    have hge : ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0∞) ≤ tauEx B ω := by
      unfold tauEx
      refine le_iInf fun n => ?_
      split_ifs with hC
      · have hlt := hne n hC
        have : ⌊(t : ℝ)⌋₊ + 1 ≤ n := by
          have := Nat.floor_lt (NNReal.coe_nonneg t) |>.mpr hlt
          omega
        exact_mod_cast this
      · exact le_top
    have hlt : (t : ℝ≥0∞) < ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
      have h1 : (t : ℝ) < ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have h2 : t < ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) := by
        rw [← NNReal.coe_lt_coe]; simpa using h1
      exact_mod_cast h2
    exact absurd (hge.trans hle) (not_le.mpr hlt)
  · rintro ⟨n, hC, hn⟩
    unfold tauEx
    refine iInf_le_of_le n ?_
    rw [if_pos hC]
    have : (n : ℝ≥0) ≤ t := by rw [← NNReal.coe_le_coe]; simpa using hn
    exact_mod_cast this

theorem E_tau_lt_top_iff {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    tauEx B ω < ⊤ ↔ ∃ n : ℕ, 1 ≤ n ∧ Real.exp ((Xd B 1 ω - 1) ^ 2) ≤ Xd B (n : ℝ≥0) ω := by
  constructor
  · intro hlt
    by_contra hne
    apply (ne_of_lt hlt)
    unfold tauEx
    refine le_antisymm le_top (le_iInf fun n => ?_)
    rw [if_neg (fun hC => hne ⟨n, hC⟩)]
  · rintro ⟨n, hC⟩
    unfold tauEx
    refine lt_of_le_of_lt (iInf_le _ n) ?_
    rw [if_pos hC]
    exact ENNReal.natCast_lt_top n

theorem E_meas_Xd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (h : GoodBM P B) (t : ℝ≥0) : Measurable (Xd B t) :=
  measurable_const.add (h.meas t)

theorem E_measSet_S :
    MeasurableSet {p : ℝ × ℝ | Real.exp ((p.1 - 1) ^ 2) ≤ p.2} :=
  measurableSet_le (Real.measurable_exp.comp ((measurable_fst.sub_const 1).pow_const 2))
    measurable_snd

theorem tau_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (h : GoodBM P B) : IsMarkovTime P (Xd B) (tauEx B) := by
  refine ⟨?_, ?_⟩
  · unfold tauEx
    refine Measurable.iInf fun n => Measurable.ite ?_ measurable_const measurable_const
    rw [Set.setOf_and]
    exact (MeasurableSet.const _).inter
      (E_measSet_S.preimage ((E_meas_Xd h 1).prodMk (E_meas_Xd h _)))
  · intro t
    have hset : {ω | tauEx B ω ≤ (t : ℝ≥0∞)} = ⋃ n : ℕ,
        {ω | (1 ≤ n ∧ Real.exp ((Xd B 1 ω - 1) ^ 2) ≤ Xd B (n : ℝ≥0) ω) ∧ (n : ℝ) ≤ t} := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion]; exact E_tau_le_iff B ω t
    rw [hset]
    refine MeasurableSet.iUnion fun n => ?_
    by_cases hn : 1 ≤ n ∧ (n : ℝ) ≤ t
    · have heq : {ω | (1 ≤ n ∧ Real.exp ((Xd B 1 ω - 1) ^ 2) ≤ Xd B (n : ℝ≥0) ω) ∧ (n : ℝ) ≤ t}
          = (fun ω => (Xd B 1 ω, Xd B (n : ℝ≥0) ω)) ⁻¹'
              {p : ℝ × ℝ | Real.exp ((p.1 - 1) ^ 2) ≤ p.2} := by
        ext ω; simp [hn.1, hn.2]
      rw [heq]
      unfold naturalPast
      rw [MeasurableSpace.measurableSet_iInf]
      intro u
      rw [MeasurableSpace.measurableSet_iInf]
      intro htu
      set m : MeasurableSpace Ω := MeasurableSpace.comap (Xd B 1) inferInstance ⊔
        MeasurableSpace.comap (Xd B (n : ℝ≥0)) inferInstance with hm
      have h1 : Measurable[m] (Xd B 1) := Measurable.of_comap_le le_sup_left
      have h2 : Measurable[m] (Xd B (n : ℝ≥0)) := Measurable.of_comap_le le_sup_right
      have hp : Measurable[m] (fun ω => (Xd B 1 ω, Xd B (n : ℝ≥0) ω)) := h1.prodMk h2
      have hS := hp E_measSet_S
      have hnu : (n : ℝ≥0) ≤ u := by
        have : (n : ℝ≥0) ≤ t := by rw [← NNReal.coe_le_coe]; simpa using hn.2
        exact this.trans htu.le
      have h1u : (1 : ℝ≥0) ≤ u := by
        have : (1 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn.1
        exact this.trans hnu
      exact (le_sup_of_le_left (sup_le (le_iSup₂_of_le (1 : ℝ≥0) h1u le_rfl)
          (le_iSup₂_of_le (n : ℝ≥0) hnu le_rfl)) : m ≤ _) _ hS
    · have heq : {ω | (1 ≤ n ∧ Real.exp ((Xd B 1 ω - 1) ^ 2) ≤ Xd B (n : ℝ≥0) ω) ∧ (n : ℝ) ≤ t}
          = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, _⟩, h2⟩
        exact hn ⟨h1, h2⟩
      rw [heq]
      exact @MeasurableSet.empty _ (naturalPast P (Xd B) t)

theorem tau_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (h : GoodBM P B) : ∀ᵐ ω ∂P, tauEx B ω < ⊤ := by
  have := h.prob
  filter_upwards [E_bm_lln h.bm] with ω hω
  rw [E_tau_lt_top_iff]
  set E := Real.exp ((Xd B 1 ω - 1) ^ 2)
  have hseq : Tendsto (fun n : ℕ => B (n : ℝ≥0) ω / ((n : ℝ≥0) : ℝ)) atTop (𝓝 0) :=
    hω.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, -(1 / 2 : ℝ) < B (n : ℝ≥0) ω / ((n : ℝ≥0) : ℝ) :=
    hseq.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_ge_atTop (max 1 ⌈2 * E⌉₊))).exists
  have hn1' : 1 ≤ n := le_trans (le_max_left _ _) hn2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hnE : 2 * E ≤ n := by
    have := Nat.le_ceil (2 * E)
    have h' : (⌈2 * E⌉₊ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn2
    linarith
  refine ⟨n, hn1', ?_⟩
  simp only [NNReal.coe_natCast] at hn1
  have hB : -(n : ℝ) / 2 < B (n : ℝ≥0) ω := by
    rw [lt_div_iff₀ hnpos] at hn1
    linarith
  simp only [Xd, NNReal.coe_natCast]
  linarith

end PSDisproof

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PSDisproof
open PeskirShiryaev.Maximality

lemma F_lintegral_exp_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (h : GoodBM P B) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-B t ω)) ∂P = ENNReal.ofReal (Real.exp ((t : ℝ) / 2)) := by
  have := h.prob
  have hmgf : mgf (B t) P (-1) = Real.exp ((t : ℝ) / 2) := by
    rw [mgf_gaussianReal (h.bm.hasLaw_eval t).map_eq]
    congr 1; ring
  have hint : Integrable (fun ω => Real.exp (-1 * B t ω)) P := by
    rw [← mgf_pos_iff, hmgf]; exact Real.exp_pos _
  rw [← hmgf, mgf, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  simp

theorem cost_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (h : GoodBM P B) (τ : Ω → ℝ≥0∞) : expectedCost pEx P (Xd B) τ < ⊤ := by
  have := h.prob
  set f : Ω → ℝ → ℝ≥0∞ := fun ω r => ENNReal.ofReal (pEx.cost (Xd B r.toNNReal ω)) with hf
  have hjoint : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable (u := B) h.cont h.meas
  have hfm : Measurable (Function.uncurry f) := by
    have h2 : Measurable (fun p : Ω × ℝ => B p.2.toNNReal p.1) :=
      hjoint.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
    have h3 : Measurable (fun p : Ω × ℝ => ((p.2.toNNReal : ℝ≥0) : ℝ)) :=
      measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp measurable_snd)
    refine ENNReal.measurable_ofReal.comp ?_
    simp only [pEx, Xd]
    exact (h3.add h2).neg.exp
  have step1 : expectedCost pEx P (Xd B) τ ≤ ∫⁻ ω, (∫⁻ r in Set.Ici (0 : ℝ), f ω r) ∂P := by
    unfold expectedCost accumulatedCost
    refine lintegral_mono fun ω => ?_
    exact lintegral_mono_set fun r hr => hr.1
  have step2 : ∫⁻ ω, (∫⁻ r in Set.Ici (0 : ℝ), f ω r) ∂P
      = ∫⁻ r in Set.Ici (0 : ℝ), (∫⁻ ω, f ω r ∂P) :=
    lintegral_lintegral_swap hfm.aemeasurable
  have step3 : ∫⁻ r in Set.Ici (0 : ℝ), (∫⁻ ω, f ω r ∂P)
      = ∫⁻ r in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(1/2) * r)) := by
    refine setLIntegral_congr_fun measurableSet_Ici fun r (hr : 0 ≤ r) => ?_
    have hr' : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr
    have : ∀ ω, f ω r = ENNReal.ofReal (Real.exp (-r)) * ENNReal.ofReal (Real.exp (-B r.toNNReal ω)) := by
      intro ω
      simp only [hf, pEx, Xd, hr']
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add]
    simp_rw [this]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, F_lintegral_exp_neg h, hr',
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have step4 : ∫⁻ r in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(1/2) * r)) < ⊤ := by
    have hI : IntegrableOn (fun r : ℝ => Real.exp (-(1/2) * r)) (Set.Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).2 (exp_neg_integrableOn_Ioi 0 (by norm_num))
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  calc expectedCost pEx P (Xd B) τ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ < ⊤ := step4

end PSDisproof

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PSDisproof
open PeskirShiryaev.Maximality

lemma G_attain {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hω : tauEx B ω < ⊤) :
    ∃ n : ℕ, 1 ≤ n ∧ Real.exp ((Xd B 1 ω - 1) ^ 2) ≤ Xd B (n : ℝ≥0) ω ∧
      tauEx B ω = (n : ℝ≥0∞) := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧ Real.exp ((Xd B 1 ω - 1) ^ 2) ≤ Xd B (n : ℝ≥0) ω := by
    by_contra hne
    push Not at hne
    apply (lt_irrefl (⊤ : ℝ≥0∞))
    calc (⊤ : ℝ≥0∞) = tauEx B ω := by
          unfold tauEx
          symm
          rw [iInf_eq_top]
          intro n
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact absurd h2 (not_le.mpr (hne n h1))
      _ < ⊤ := hω
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  unfold tauEx
  apply le_antisymm
  · refine (iInf_le _ (Nat.find hex)).trans ?_
    rw [if_pos (Nat.find_spec hex)]
  · refine le_iInf fun n => ?_
    split_ifs with hn
    · exact_mod_cast Nat.find_min' hex hn
    · exact le_top

lemma G_lintegral_exp_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (h : GoodBM P B) : ∫⁻ ω, ENNReal.ofReal (Real.exp ((B 1 ω) ^ 2)) ∂P = ⊤ := by
  have hlaw := h.bm.hasLaw_eval 1
  rw [hlaw.lintegral_comp (f := fun y => ENNReal.ofReal (Real.exp (y ^ 2))) (by fun_prop)]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  set c : ℝ := (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ with hc
  have hcpos : 0 < c := by
    rw [hc]; positivity
  apply eq_top_iff.mpr
  calc (⊤ : ℝ≥0∞) = ∫⁻ _ : ℝ, ENNReal.ofReal c ∂volume := by
        rw [lintegral_const, Real.volume_univ, ENNReal.mul_top]
        exact (ENNReal.ofReal_pos.mpr hcpos).ne'
    _ ≤ _ := by
        refine lintegral_mono fun y => ?_
        simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [← hc, mul_assoc, ← Real.exp_add]
        have : 1 ≤ Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) + y ^ 2) := by
          apply Real.one_le_exp
          simp only [NNReal.coe_one, sub_zero]
          nlinarith [sq_nonneg y]
        nlinarith

theorem max_infinite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (h : GoodBM P B) (hfin : ∀ᵐ ω ∂P, tauEx B ω < ⊤) :
    ∫⁻ ω, ENNReal.ofReal (runningMaximum (Xd B) 0 (tauEx B ω).toNNReal ω - 0) ∂P = ⊤ := by
  apply eq_top_iff.mpr
  rw [← G_lintegral_exp_sq h]
  refine lintegral_mono_ae ?_
  filter_upwards [hfin] with ω hω
  obtain ⟨n, -, hn, htau⟩ := G_attain B ω hω
  apply ENNReal.ofReal_le_ofReal
  have h1 : Xd B 1 ω - 1 = B 1 ω := by simp [Xd]
  rw [h1] at hn
  have htn : (tauEx B ω).toNNReal = (n : ℝ≥0) := by rw [htau]; simp
  rw [htn, sub_zero]
  have hcont : Continuous (fun r => Xd B r ω) :=
    NNReal.continuous_coe.add (h.cont ω)
  have hbdd : BddAbove ((fun r => Xd B r ω) '' Set.Icc 0 (n : ℝ≥0)) :=
    (isCompact_Icc.image hcont).bddAbove
  have hmem : Xd B (n : ℝ≥0) ω ∈ (fun r => Xd B r ω) '' Set.Icc 0 (n : ℝ≥0) :=
    ⟨n, ⟨bot_le, le_rfl⟩, rfl⟩
  unfold runningMaximum
  exact hn.trans ((le_csSup hbdd hmem).trans (le_max_right _ _))

end PSDisproof

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PSDisproof
open PeskirShiryaev.Maximality

universe u

theorem reward_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (h : GoodBM P B) : reward pEx P (Xd B) 0 (tauEx B) = ⊤ := by
  unfold reward
  rw [max_infinite h (tau_finite h)]
  have hc := cost_finite h (tauEx B)
  lift expectedCost pEx P (Xd B) (tauEx B) to ℝ≥0 using hc.ne with c
  simp only [EReal.coe_zero, zero_add, EReal.coe_ennreal_top]
  exact EReal.top_sub_coe _

theorem disproof : ¬ (∀ {Ω : Type u} [MeasurableSpace Ω]
    (p : Coefficients) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (x s : ℝ)
    (hX : Diffusion p P X x) (hxs : x ≤ s),
    (∀ g : ℝ → ℝ, MaximalBoundary p g →
      value p P X s = (candidate p g x s : EReal) ∧
      IsMarkovTime P X (boundaryTime X s g) ∧
      (∀ᵐ ω ∂P, boundaryTime X s g ω < ⊤) ∧
      (expectedCost p P X (boundaryTime X s g) < ⊤ →
        OptimalTime p P X s (boundaryTime X s g)) ∧
      (expectedCost p P X (boundaryTime X s g) = ⊤ → BoundaryApproximation p P X s g) ∧
      (∀ τ : Ω → ℝ≥0∞, OptimalTime p P X s τ →
        (∀ᵐ ω ∂P, boundaryTime X s g ω ≤ τ ω) ∧
        OptimalTime p P X s (boundaryTime X s g))) ∧
    ((¬ ∃ g : ℝ → ℝ, MaximalBoundary p g) →
      value p P X s = ⊤ ∧ ¬ ∃ τ : Ω → ℝ≥0∞, OptimalTime p P X s τ)) := by
  intro H
  obtain ⟨Ω, mΩ, P, B, hB⟩ := exists_goodBM.{u}
  obtain ⟨hv, hno⟩ := (H pEx P (Xd B) 0 0 (diffusion_Xd hB) le_rfl).2
    (fun ⟨g, hg⟩ => no_admissible g hg.1)
  exact hno ⟨tauEx B, ⟨tau_markov hB, tau_finite hB, cost_finite hB _⟩, by
    rw [reward_top hB, hv]⟩

end PSDisproof

open MeasureTheory
open scoped ENNReal NNReal
open PeskirShiryaev.Maximality



theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω]
    (p : Coefficients) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (x s : ℝ)
    (hX : Diffusion p P X x) (hxs : x ≤ s),
    (∀ g : ℝ → ℝ, MaximalBoundary p g →
      value p P X s = (candidate p g x s : EReal) ∧
      IsMarkovTime P X (boundaryTime X s g) ∧
      (∀ᵐ ω ∂P, boundaryTime X s g ω < ⊤) ∧
      (expectedCost p P X (boundaryTime X s g) < ⊤ →
        OptimalTime p P X s (boundaryTime X s g)) ∧
      (expectedCost p P X (boundaryTime X s g) = ⊤ → BoundaryApproximation p P X s g) ∧
      (∀ τ : Ω → ℝ≥0∞, OptimalTime p P X s τ →
        (∀ᵐ ω ∂P, boundaryTime X s g ω ≤ τ ω) ∧
        OptimalTime p P X s (boundaryTime X s g))) ∧
    ((¬ ∃ g : ℝ → ℝ, MaximalBoundary p g) →
      value p P X s = ⊤ ∧ ¬ ∃ τ : Ω → ℝ≥0∞, OptimalTime p P X s τ)) :=
  PSDisproof.disproof.{0}