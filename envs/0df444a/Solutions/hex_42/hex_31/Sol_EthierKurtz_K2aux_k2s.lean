-- Prove2me | solution 1 for EthierKurtz.K2aux.k2s
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:32:39.773506+00:00
-- url     : https://prove2.me/submissions/e0b2c007-b646-4284-afdc-455044213050

import Theorems.hex_db.hex_1f.Thm_EthierKurtz_rightCont_martingale_stopped
import Theorems.hex_93.hex_21.Thm_EthierKurtz_diffusionExit_isStoppingTime
import Theorems.hex_29.hex_4e.Thm_EthierKurtz_path_integral_measurable
import Theorems.hex_63.hex_b7.Thm_EthierKurtz_diffusion_stopped_modulus
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid
import Theorems.hex_f7.hex_63.Thm_EthierKurtz_K2aux_integral_proc_meas
import Theorems.hex_40.hex_d3.Thm_EthierKurtz_K2aux_intervalIntegrable_path
import Theorems.hex_b0.hex_64.Thm_EthierKurtz_K2aux_key_bound

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- stopped càdlàg processes are càdlàg -/
lemma stopped_cadlag {E : Type*} [TopologicalSpace E] {X : ℝ≥0 → Ω → E}
    (hXpath : HasCadlagPaths X) (τ : Ω → WithTop ℝ≥0) :
    HasCadlagPaths (stoppedProcess X τ) := by
  intro w
  cases h : τ w with
  | top =>
    have : (fun s => stoppedProcess X τ s w) = fun s => X s w := by
      funext s
      show X (min (s : WithTop ℝ≥0) (τ w)).untopA w = X s w
      rw [h, min_top_right]; rfl
    rw [this]
    exact hXpath w
  | coe x =>
    have : (fun s => stoppedProcess X τ s w) = fun s => X (min s x) w := by
      funext s
      show X (min (s : WithTop ℝ≥0) (τ w)).untopA w = X (min s x) w
      rw [h, ← WithTop.coe_min]; rfl
    rw [this]
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · exact ContinuousWithinAt.comp (f := fun s => min s x) (g := fun u => X u w)
        ((hXpath w).1 (min v x))
        ((Continuous.min continuous_id continuous_const :
          Continuous fun v' : ℝ≥0 => min v' x).continuousWithinAt)
        (fun v' (hv' : v ≤ v') => (min_le_min_right x hv' : min v x ≤ min v' x))
    · by_cases hvx : v ≤ x
      · obtain ⟨a, ha⟩ := (hXpath w).2 v hv
        refine ⟨a, ha.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with v' hv'
        show X v' w = X (min v' x) w
        rw [min_eq_left (le_trans (le_of_lt hv') hvx)]
      · push Not at hvx
        refine ⟨X x w, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hvx] with v' hv'
        show X x w = X (min v' x) w
        rw [min_eq_right hv'.1.le]

lemma stopped_of_le {β : Type*} (X : ℝ≥0 → Ω → β) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (t : ℝ≥0)
    (h : (t : WithTop ℝ≥0) ≤ τ ω) : stoppedProcess X τ t ω = X t ω := by
  simp only [stoppedProcess, min_eq_left h]; rfl

lemma norm_lt_of_lt_exit {d : ℕ} (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (r : ℝ) (ω : Ω)
    (w : ℝ≥0) (hw : (w : WithTop ℝ≥0) < diffusionExit Y r ω) : ‖Y w ω‖ < r := by
  by_contra h
  push Not at h
  have : diffusionExit Y r ω ≤ w := sInf_le ⟨w, rfl, Or.inl h⟩
  exact absurd hw (not_lt.2 this)

lemma tendsto_real_localizing {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsLocalizingSequence ℱ σ P) (T : ℝ≥0) :
    Tendsto (fun m => P.real {ω | σ m ω < T}) atTop (𝓝 0) := by
  set W : ℕ → Set Ω := fun n => ⋃ m, ⋃ (_ : n ≤ m), {ω | σ m ω < T}
  have hWanti : Antitone W := by
    intro n n' h ω hω
    simp only [W, Set.mem_iUnion] at hω ⊢
    obtain ⟨m, hm, h'⟩ := hω; exact ⟨m, h.trans hm, h'⟩
  have hWm : ∀ n, MeasurableSet (W n) := fun n => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun _ => ℱ.le _ _ ((hσ.isStoppingTime m).measurableSet_lt T)
  have hnull : P (⋂ n, W n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hσ.tendsto_top)
    intro ω hω
    simp only [Set.mem_iInter, W, Set.mem_iUnion] at hω
    simp only [Set.mem_ofPred_eq]
    intro ht
    obtain ⟨n, hn⟩ := eventually_atTop.1
      (ht.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T)))
    obtain ⟨m, hm, hm'⟩ := hω n
    exact absurd (hn m hm) (not_lt.2 hm'.le)
  have t1 := tendsto_measure_iInter_atTop (μ := P) (fun n => (hWm n).nullMeasurableSet) hWanti
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at t1
  have t2 : Tendsto (fun n => P.real (W n)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal (ENNReal.zero_ne_top)).comp t1
    simpa [Function.comp_def, measureReal_def] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t2
    (fun n => measureReal_nonneg) (fun n => measureReal_mono (μ := P) (fun ω hω => ?_)
      (measure_ne_top _ _))
  simp only [W, Set.mem_iUnion]; exact ⟨n, le_rfl, hω⟩

section gen
variable {E : Type*} [NormedAddCommGroup E]

variable [MeasurableSpace E] [BorelSpace E]

end gen

section incr
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

end incr

section extra
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma isStoppingTime_finset_inf {ι : Type*} {ℱ : Filtration ℝ≥0 mΩ} (τ : ι → Ω → WithTop ℝ≥0)
    (hτ : ∀ i, IsStoppingTime ℱ (τ i)) (S : Finset ι) :
    IsStoppingTime ℱ (fun ω => S.inf (fun i => τ i ω)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro t
    have : {ω : Ω | (∅ : Finset ι).inf (fun i => τ i ω) ≤ (t : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp only [Finset.inf_empty, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact WithTop.not_top_le_coe t
    rw [this]; exact @MeasurableSet.empty _ (ℱ t)
  | insert a S ha ih =>
    have : (fun ω => (insert a S).inf (fun i => τ i ω)) =
        fun ω => min (τ a ω) (S.inf (fun i => τ i ω)) := by
      funext ω; rw [Finset.inf_insert]
    rw [this]; exact (hτ a).min ih

lemma finset_inf_le {ι : Type*} (τ : ι → WithTop ℝ≥0) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    S.inf τ ≤ τ i := Finset.inf_le hi

lemma cadlag_sub {d : ℕ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : HasCadlagPaths X)
    (hY : HasCadlagPaths Y) : HasCadlagPaths (fun t w => X t w - Y t w) := by
  intro w
  refine ⟨fun t => ((hX w).1 t).sub ((hY w).1 t), fun t ht => ?_⟩
  obtain ⟨a, ha⟩ := (hX w).2 t ht
  obtain ⟨b, hb⟩ := (hY w).2 t ht
  exact ⟨a - b, ha.sub hb⟩

lemma cadlag_const_stop {β : Type*} [TopologicalSpace β] {X : ℝ≥0 → Ω → β}
    (hX : HasCadlagPaths X) (c : ℝ≥0) :
    HasCadlagPaths (stoppedProcess X (fun _ => (c : WithTop ℝ≥0))) :=
  stopped_cadlag hX _

lemma stopped_const_apply {β : Type*} (X : ℝ≥0 → Ω → β) (c u : ℝ≥0) (w : Ω) :
    stoppedProcess X (fun _ => (c : WithTop ℝ≥0)) u w = X (min u c) w := by
  simp only [stoppedProcess]; rw [← WithTop.coe_min]; rfl

lemma exit_lt_iff {d : ℕ} (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (r : ℝ) (ω : Ω)
    (c : WithTop ℝ≥0) (h : diffusionExit Y r ω < c) :
    ∃ u : ℝ≥0, (u : WithTop ℝ≥0) < c ∧
      (r ≤ ‖Y u ω‖ ∨ (0 < u ∧ r ≤ ‖Function.leftLim (fun v => Y v ω) u‖)) := by
  obtain ⟨x, hx, hxc⟩ := sInf_lt_iff.1 h
  obtain ⟨u, rfl, hu⟩ := hx
  exact ⟨u, hxc, hu⟩

lemma gp_mono (s t : ℝ≥0) (N : ℕ) {k l : ℕ} (h : k ≤ l) : gp s t N k ≤ gp s t N l := by
  unfold gp; gcongr

lemma gp_succ_sub (s t : ℝ≥0) (N k : ℕ) :
    ((gp s t N (k + 1) : ℝ) - gp s t N k) = ((t - s : ℝ≥0) : ℝ) / N := by
  simp only [gp, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div]
  push_cast; ring

end extra

section k2h
variable {d : ℕ}

section mart
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ}

end mart

end k2h

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section path
variable {d : ℕ}

end path

section riem
variable {d : ℕ}

end riem

section incr2
variable {d : ℕ}

end incr2

section pmain
variable {d : ℕ}

end pmain

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section martz
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end martz

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2e
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

lemma continuous_single0 : Continuous (fun x : ℝ => (EuclideanSpace.single (0 : Fin 1) x :
    EuclideanSpace ℝ (Fin 1))) := by
  refine Metric.continuous_iff.2 fun b ε hε => ⟨ε, hε, fun a h => ?_⟩
  rw [dist_eq_norm, EuclideanSpace.single, EuclideanSpace.single, ← PiLp.single_sub,
    PiLp.norm_single]
  simpa [dist_eq_norm] using h

lemma leftLim_norm_le {E : Type*} [NormedAddCommGroup E] (y : ℝ≥0 → E) (u : ℝ≥0) (hu : 0 < u)
    (hy : ∃ L, Tendsto y (𝓝[<] u) (𝓝 L)) (S : ℝ) (h : ∀ v < u, ‖y v‖ ≤ S) :
    ‖Function.leftLim y u‖ ≤ S := by
  obtain ⟨L, hL⟩ := hy
  haveI : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  rw [leftLim_eq_of_tendsto hL]
  refine le_of_tendsto hL.norm ?_
  filter_upwards [self_mem_nhdsWithin] with v hv using h v hv

lemma norm_single0_sub (x y : ℝ) : ‖(EuclideanSpace.single (0 : Fin 1) x :
    EuclideanSpace ℝ (Fin 1)) - EuclideanSpace.single 0 y‖ = |x - y| := by
  rw [EuclideanSpace.single, EuclideanSpace.single, ← PiLp.single_sub, PiLp.norm_single,
    Real.norm_eq_abs]

lemma norm_single0 (x : ℝ) : ‖(EuclideanSpace.single (0 : Fin 1) x :
    EuclideanSpace ℝ (Fin 1))‖ = |x| := by
  rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

lemma jump_single {E : Type*} [NormedAddCommGroup E] (y : ℝ≥0 → E) (p : E → ℝ)
    (hp : Continuous p) (hpl : ∀ x x', |p x - p x'| ≤ ‖x - x'‖) (I : ℝ≥0 → ℝ)
    (hI : Continuous I) (v : ℝ≥0) (hv : 0 < v) (hy : ∃ L, Tendsto y (𝓝[<] v) (𝓝 L)) :
    ‖(EuclideanSpace.single (0 : Fin 1) (p (y v) - I v) : EuclideanSpace ℝ (Fin 1)) -
      Function.leftLim (fun u => (EuclideanSpace.single (0 : Fin 1) (p (y u) - I u) :
        EuclideanSpace ℝ (Fin 1))) v‖ ≤ ‖y v - Function.leftLim y v‖ := by
  obtain ⟨L, hL⟩ := hy
  haveI : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv⟩
  have h2 : Tendsto (fun u => (EuclideanSpace.single (0 : Fin 1) (p (y u) - I u) :
      EuclideanSpace ℝ (Fin 1))) (𝓝[<] v) (𝓝 (EuclideanSpace.single 0 (p L - I v))) :=
    (continuous_single0.tendsto _).comp (((hp.tendsto L).comp hL).sub
      ((hI.tendsto v).mono_left nhdsWithin_le_nhds))
  rw [leftLim_eq_of_tendsto h2, leftLim_eq_of_tendsto hL, norm_single0_sub]
  have := hpl (y v) L
  calc |p (y v) - I v - (p L - I v)| = |p (y v) - p L| := by ring_nf
    _ ≤ _ := this

lemma disc_le (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (hR : HasCadlagPaths R) (ι : ℝ) (w : Ω)
    (v : ℝ≥0) (hv : (v : WithTop ℝ≥0) ≤ diffusionExit R ι w) (h0 : ‖R 0 w‖ ≤ ι) :
    ‖R v w‖ ≤ ι + (if 0 < v then ‖R v w - Function.leftLim (fun u => R u w) v‖ else 0) := by
  by_cases hv0 : 0 < v
  · rw [if_pos hv0]
    rcases hv.lt_or_eq with hlt | heq
    · have := norm_lt_of_lt_exit R ι w v hlt
      linarith [norm_nonneg (R v w - Function.leftLim (fun u => R u w) v)]
    · have hll : ‖Function.leftLim (fun u => R u w) v‖ ≤ ι :=
        leftLim_norm_le _ v hv0 ((hR w).2 v hv0) ι fun u hu =>
          (norm_lt_of_lt_exit R ι w u (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hu) hv)).le
      calc ‖R v w‖ = ‖(R v w - Function.leftLim (fun u => R u w) v) +
            Function.leftLim (fun u => R u w) v‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by linarith
  · have : v = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hv0)
    subst this
    simp only [lt_irrefl, if_false, add_zero]; exact h0

end k2e

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2f
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2f

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2s
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

lemma exit_disc (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (hR : HasCadlagPaths R) (ι : ℝ)
    (w : Ω) (c : WithTop ℝ≥0) (hc : diffusionExit R ι w < c) (D : ℝ≥0∞)
    (hD : ∀ u : ℝ≥0, (u : WithTop ℝ≥0) < c → ENNReal.ofReal ‖R u w‖ ≤ D) :
    ENNReal.ofReal ι ≤ D := by
  obtain ⟨u, huc, h | ⟨hu0, h⟩⟩ := exit_lt_iff R ι w c hc
  · exact (ENNReal.ofReal_le_ofReal h).trans (hD u huc)
  · by_cases hDt : D = ⊤
    · rw [hDt]; exact le_top
    · have hle : ‖Function.leftLim (fun v => R v w) u‖ ≤ D.toReal :=
        leftLim_norm_le _ u hu0 ((hR w).2 u hu0) D.toReal fun v hv =>
          (ENNReal.ofReal_le_iff_le_toReal hDt).1 (hD v (lt_trans (WithTop.coe_lt_coe.2 hv) huc))
      exact (ENNReal.ofReal_le_iff_le_toReal hDt).2 (h.trans hle)

lemma exit_half (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hV : HasCadlagPaths V) (ε : ℝ)
    (hε : 0 < ε) (w : Ω) (c : WithTop ℝ≥0) (hc : diffusionExit V ε w < c) :
    ∃ u : ℝ≥0, (u : WithTop ℝ≥0) < c ∧ ε / 2 ≤ ‖V u w‖ := by
  obtain ⟨u, huc, h | ⟨hu0, h⟩⟩ := exit_lt_iff V ε w c hc
  · exact ⟨u, huc, by linarith⟩
  · by_contra hcon
    push Not at hcon
    have hle : ‖Function.leftLim (fun v => V v w) u‖ ≤ ε / 2 :=
      leftLim_norm_le _ u hu0 ((hV w).2 u hu0) (ε / 2) fun v hv =>
        (hcon v (lt_trans (WithTop.coe_lt_coe.2 hv) huc)).le
    linarith

end k2s

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section gen
variable {d : ℕ}

end gen

end EthierKurtz.K2aux

open EthierKurtz EthierKurtz.K2aux
set_option maxHeartbeats 4000000 in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : Continuous a)
    (hb : Continuous b) (P : Measure Ω) [IsProbabilityMeasure P]
    (X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (A : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ)
    (hXad : ∀ t, Measurable[ℱ t] (X t)) (hBad : ∀ t, Measurable[ℱ t] (B t))
    (hAad : ∀ t i j, Measurable[ℱ t] (fun w => A t w i j))
    (hXpath : HasCadlagPaths X) (hBpath : HasCadlagPaths B)
    (hApath : ∀ i j, HasCadlagPaths (fun t w => A t w i j))
    (hM : ∀ i, IsSourceLocalMartingale P ℱ (fun t w => X t w i - B t w i))
    (hMM : ∀ i j, IsSourceLocalMartingale P ℱ
      (fun t w => (X t w i - B t w i) * (X t w j - B t w j) - A t w i j))
    (r : ℝ) (hr : 0 < r) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (ρ : ℝ) (hρr : ρ < r) (hvan : ∀ z, ρ < ‖z‖ → diffusionMatrixOperator a b f z = 0)
    (C0 C1 C2 Cb Ca G : ℝ) (hC0 : ∀ z, |f z| ≤ C0) (hC1 : ∀ z, ‖fderiv ℝ f z‖ ≤ C1)
    (hC2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C2)
    (hCb : ∀ z, ‖z‖ ≤ r → ‖b z‖ ≤ Cb) (hCa : ∀ z, ‖z‖ ≤ r → ∀ i j, |a z i j| ≤ Ca)
    (hG : ∀ z, |diffusionMatrixOperator a b f z| ≤ G)
    (ε ω1 ω2 : ℝ) (hε : 0 < ε)
    (hω1 : ∀ z z', dist z z' ≤ ε → ‖fderiv ℝ f z - fderiv ℝ f z'‖ ≤ ω1)
    (hω2 : ∀ z z', dist z z' ≤ 2 * ε →
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z'‖ ≤ ω2)
    (hCbp : 0 ≤ Cb) (hCap : 0 ≤ Ca) (hω1p : 0 ≤ ω1)
    (s t : ℝ≥0) (hst : s ≤ t) (N : ℕ) (hN : 0 < N) (ι : ℝ) (hι : 0 < ι) (hι2 : ι ≤ 1 / 2)
    (H : Ω → ℝ) (hH : StronglyMeasurable[ℱ s] H) (CH : ℝ) (hCH : ∀ w, |H w| ≤ CH)
    (hJX : expectedStoppedMaxJump P X 2 t (diffusionExit X r) ≠ ∞)
    (hJB : expectedStoppedMaxJump P B 2 t (diffusionExit X r) ≠ ∞)
    (hJA : ∀ i j, expectedStoppedMaxJump P (fun t w => A t w i j) 1 t (diffusionExit X r) ≠ ∞) :
    |∫ w, (f (stoppedProcess X (diffusionExit X r) t w) -
        f (stoppedProcess X (diffusionExit X r) s w) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
          (stoppedProcess X (diffusionExit X r) u.toNNReal w)) * H w ∂P| ≤
      CH * k2err d C0 C1 C2 Cb Ca G ω1 ω2 ε r ρ ((t : ℝ) - s) N ι
        (expectedStoppedMaxJump P X 2 t (diffusionExit X r)).toReal
        (expectedStoppedMaxJump P B 2 t (diffusionExit X r)).toReal
        (∑ i, ∑ j, (expectedStoppedMaxJump P (fun t w => A t w i j) 1 t
          (diffusionExit X r)).toReal)
        (∑ i, (P {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X (fun t w => B t w i)
            (fun x => b x i) t (diffusionExit X r) w}).toReal +
          ∑ i, ∑ j, (P {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X (fun t w => A t w i j)
            (fun x => a x i j) t (diffusionExit X r) w}).toReal)
        (P {w | ∃ u v : ℝ≥0, u ≤ t ∧ v ≤ t ∧ dist u v ≤ ((t : ℝ) - s) / N ∧
          ε / 2 ≤ ‖stoppedProcess X (diffusionExit X r) u w -
            stoppedProcess X (diffusionExit X r) v w‖}).toReal := by
  classical
  set τ : Ω → WithTop ℝ≥0 := diffusionExit X r with hτdef
  have hτST : IsStoppingTime ℱ τ := diffusionExit_isStoppingTime ℱ X hXad hXpath r
  set T : ℝ := (t : ℝ) - s with hTdef
  have hT0 : 0 ≤ T := sub_nonneg.2 (by exact_mod_cast hst)
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
    exact zero_ne_one h1
  have hCH0 : 0 ≤ CH := (abs_nonneg _).trans (hCH (Classical.arbitrary Ω))
  have hproj : ∀ i : Fin d, Continuous (fun x : EuclideanSpace ℝ (Fin d) => x i) :=
    fun i => PiLp.continuous_apply 2 _ i
  have hcomp : ∀ (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), HasCadlagPaths Y →
      ∀ i, HasCadlagPaths (fun t w => Y t w i) := by
    intro Y hY i w
    refine ⟨fun t => (hproj i).continuousAt.comp_continuousWithinAt ((hY w).1 t),
      fun t ht => ?_⟩
    obtain ⟨c', hc'⟩ := (hY w).2 t ht
    exact ⟨c' i, ((hproj i).tendsto c').comp hc'⟩
  -- integral processes
  set IB : Fin d → ℝ≥0 → Ω → ℝ := fun i u w => ∫ v in (0 : ℝ)..(u : ℝ), b (X v.toNNReal w) i
    with hIBdef
  set IA : Fin d → Fin d → ℝ≥0 → Ω → ℝ :=
    fun i j u w => ∫ v in (0 : ℝ)..(u : ℝ), a (X v.toNNReal w) i j with hIAdef
  have hgb : ∀ i, Continuous (fun x : EuclideanSpace ℝ (Fin d) => b x i) :=
    fun i => (hproj i).comp hb
  have hga : ∀ i j, Continuous (fun x : EuclideanSpace ℝ (Fin d) => a x i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp ha)
  have hIBm : ∀ i u, Measurable[ℱ u] (IB i u) := fun i u =>
    integral_proc_meas ℱ X hXad hXpath _ (hgb i) u
  have hIAm : ∀ i j u, Measurable[ℱ u] (IA i j u) := fun i j u =>
    integral_proc_meas ℱ X hXad hXpath _ (hga i j) u
  have hIBc : ∀ i w, Continuous (fun u : ℝ≥0 => IB i u w) := fun i w =>
    (intervalIntegral.continuous_primitive (fun a' b' => intervalIntegrable_path
      ((hXpath w).1) ((hXpath w).2) (hgb i) a' b') 0).comp NNReal.continuous_coe
  have hIAc : ∀ i j w, Continuous (fun u : ℝ≥0 => IA i j u w) := fun i j w =>
    (intervalIntegral.continuous_primitive (fun a' b' => intervalIntegrable_path
      ((hXpath w).1) ((hXpath w).2) (hga i j) a' b') 0).comp NNReal.continuous_coe
  -- discrepancy processes and their exit times
  set RB : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun i u w => EuclideanSpace.single 0 (B u w i - IB i u w) with hRBdef
  set RA : Fin d → Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun i j u w => EuclideanSpace.single 0 (A u w i j - IA i j u w) with hRAdef
  have hRBad : ∀ i u, Measurable[ℱ u] (RB i u) := fun i u =>
    continuous_single0.measurable.comp (((hproj i).measurable.comp (hBad u)).sub (hIBm i u))
  have hRAad : ∀ i j u, Measurable[ℱ u] (RA i j u) := fun i j u =>
    continuous_single0.measurable.comp ((hAad u i j).sub (hIAm i j u))
  have hRBpath : ∀ i, HasCadlagPaths (RB i) := by
    intro i w
    refine ⟨fun u => continuous_single0.continuousAt.comp_continuousWithinAt
      (((hcomp B hBpath i w).1 u).sub ((hIBc i w).continuousWithinAt)), fun u hu => ?_⟩
    obtain ⟨c', hc'⟩ := (hcomp B hBpath i w).2 u hu
    exact ⟨_, (continuous_single0.tendsto _).comp (hc'.sub
      (((hIBc i w).tendsto u).mono_left nhdsWithin_le_nhds))⟩
  have hRApath : ∀ i j, HasCadlagPaths (RA i j) := by
    intro i j w
    refine ⟨fun u => continuous_single0.continuousAt.comp_continuousWithinAt
      (((hApath i j w).1 u).sub ((hIAc i j w).continuousWithinAt)), fun u hu => ?_⟩
    obtain ⟨c', hc'⟩ := (hApath i j w).2 u hu
    exact ⟨_, (continuous_single0.tendsto _).comp (hc'.sub
      (((hIAc i j w).tendsto u).mono_left nhdsWithin_le_nhds))⟩
  set σ : Ω → WithTop ℝ≥0 := fun w =>
    min (Finset.univ.inf fun i => diffusionExit (RB i) ι w)
      (Finset.univ.inf fun p : Fin d × Fin d => diffusionExit (RA p.1 p.2) ι w) with hσdef
  have hσST : IsStoppingTime ℱ σ :=
    (isStoppingTime_finset_inf (fun i => diffusionExit (RB i) ι)
      (fun i => diffusionExit_isStoppingTime ℱ (RB i) (hRBad i) (hRBpath i) ι) _).min
    (isStoppingTime_finset_inf (fun p : Fin d × Fin d => diffusionExit (RA p.1 p.2) ι)
      (fun p => diffusionExit_isStoppingTime ℱ (RA p.1 p.2) (hRAad p.1 p.2) (hRApath p.1 p.2) ι) _)
  -- grid oscillation exit
  set V : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k u w => X (min u (gp s t N (k + 1))) w - X (min u (gp s t N k)) w with hVdef
  have hVad : ∀ k u, Measurable[ℱ u] (V k u) := fun k u =>
    ((hXad _).mono (ℱ.mono (min_le_left _ _)) le_rfl).sub
      ((hXad _).mono (ℱ.mono (min_le_left _ _)) le_rfl)
  have hVpath : ∀ k, HasCadlagPaths (V k) := by
    intro k
    have h1 := cadlag_const_stop hXpath (gp s t N (k + 1))
    have h2 := cadlag_const_stop hXpath (gp s t N k)
    have := cadlag_sub h1 h2
    convert this using 2 with u w
    simp only [hVdef, stopped_const_apply]
  set ζ : Ω → WithTop ℝ≥0 := fun w => (Finset.range N).inf fun k => diffusionExit (V k) ε w
    with hζdef
  have hζST : IsStoppingTime ℱ ζ :=
    isStoppingTime_finset_inf (fun k => diffusionExit (V k) ε)
      (fun k => diffusionExit_isStoppingTime ℱ (V k) (hVad k) (hVpath k) ε) _
  -- localization
  choose σM hσMloc hσMmart using hM
  choose σMM hσMMloc hσMMmart using hMM
  set ρL : ℕ → Ω → WithTop ℝ≥0 := fun m w =>
    min (Finset.univ.inf fun i => σM i m w)
      (Finset.univ.inf fun p : Fin d × Fin d => σMM p.1 p.2 m w) with hρLdef
  have hρST : ∀ m, IsStoppingTime ℱ (ρL m) := fun m =>
    (isStoppingTime_finset_inf (fun i => σM i m) (fun i => (hσMloc i).isStoppingTime m) _).min
      (isStoppingTime_finset_inf (fun p : Fin d × Fin d => σMM p.1 p.2 m)
        (fun p => (hσMMloc p.1 p.2).isStoppingTime m) _)
  have hρlim : Tendsto (fun m => P.real {w | ρL m w < t}) atTop (𝓝 0) := by
    have hsub : ∀ m, {w | ρL m w < t} ⊆ (⋃ i ∈ (Finset.univ : Finset (Fin d)),
        {w | σM i m w < t}) ∪ ⋃ p ∈ (Finset.univ : Finset (Fin d × Fin d)),
          {w | σMM p.1 p.2 m w < t} := by
      intro m w hw
      simp only [Set.mem_setOf_eq, hρLdef] at hw
      rcases min_lt_iff.1 hw with h | h
      · left
        by_contra hc
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop, not_exists, not_and,
          not_lt] at hc
        exact absurd h (not_lt.2 (Finset.le_inf fun i _ => hc i (Finset.mem_univ _)))
      · right
        by_contra hc
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop, not_exists, not_and,
          not_lt] at hc
        exact absurd h (not_lt.2 (Finset.le_inf fun p _ => hc p (Finset.mem_univ _)))
    have hbound : ∀ m, P.real {w | ρL m w < t} ≤
        ∑ i, P.real {w | σM i m w < t} + ∑ p : Fin d × Fin d, P.real {w | σMM p.1 p.2 m w < t} :=
      fun m => (measureReal_mono (hsub m) (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_biUnion_finset_le _ _)
          (measureReal_biUnion_finset_le _ _)))
    have hsum : Tendsto (fun m => ∑ i, P.real {w | σM i m w < t} +
        ∑ p : Fin d × Fin d, P.real {w | σMM p.1 p.2 m w < t}) atTop (𝓝 0) := by
      have := (tendsto_finset_sum (Finset.univ : Finset (Fin d)) fun i _ =>
        tendsto_real_localizing (hσMloc i) t).add
        (tendsto_finset_sum (Finset.univ : Finset (Fin d × Fin d)) fun p _ =>
          tendsto_real_localizing (hσMMloc p.1 p.2) t)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun m => measureReal_nonneg) hbound
  -- F and θ
  set F : Set Ω := {w | ∀ i, |B 0 w i| ≤ ι} ∩ {w | ∀ i j, |A 0 w i j| ≤ ι} with hFdef
  have hF : MeasurableSet[ℱ 0] F := by
    refine MeasurableSet.inter ?_ ?_
    · simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le
        (continuous_abs.measurable.comp ((hproj i).measurable.comp (hBad 0))) measurable_const
    · simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_le
        (continuous_abs.measurable.comp (hAad 0 i j)) measurable_const
  set θ : ℕ → Ω → WithTop ℝ≥0 := fun m w =>
    if w ∈ F then min (τ w) (min (σ w) (min (ζ w) (min (ρL m w) (t : WithTop ℝ≥0)))) else 0
    with hθdef
  have hθST : ∀ m, IsStoppingTime ℱ (θ m) := by
    intro m u
    have hmin : IsStoppingTime ℱ (fun w => min (τ w) (min (σ w) (min (ζ w)
        (min (ρL m w) (t : WithTop ℝ≥0))))) :=
      hτST.min (hσST.min (hζST.min ((hρST m).min_const t)))
    have hFu : MeasurableSet[ℱ u] F := ℱ.mono bot_le _ hF
    have : {w | θ m w ≤ (u : WithTop ℝ≥0)} = (F ∩ {w | min (τ w) (min (σ w) (min (ζ w)
        (min (ρL m w) (t : WithTop ℝ≥0)))) ≤ (u : WithTop ℝ≥0)}) ∪ Fᶜ := by
      ext w
      by_cases hw : w ∈ F
      · simp [hθdef, hw]
      · simp only [hθdef, hw, if_false, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff,
          false_and, Set.mem_compl_iff, not_false_eq_true, or_true, iff_true]
        exact bot_le
    rw [this]
    exact (hFu.inter (hmin u)).union hFu.compl
  -- the key bound for each localization level
  have key : ∀ m, |∫ w, (f (stoppedProcess X τ t w) - f (stoppedProcess X τ s w) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
          (stoppedProcess X τ u.toNNReal w)) * H w ∂P| ≤
      CH * (k2err d C0 C1 C2 Cb Ca G ω1 ω2 ε r ρ T N ι
        (expectedStoppedMaxJump P X 2 t τ).toReal
        (expectedStoppedMaxJump P B 2 t τ).toReal
        (∑ i, ∑ j, (expectedStoppedMaxJump P (fun t w => A t w i j) 1 t τ).toReal)
        (∑ i, (P {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X (fun t w => B t w i)
            (fun x => b x i) t τ w}).toReal +
          ∑ i, ∑ j, (P {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X (fun t w => A t w i j)
            (fun x => a x i j) t τ w}).toReal)
        (P {w | ∃ u v : ℝ≥0, u ≤ t ∧ v ≤ t ∧ dist u v ≤ ((t : ℝ) - s) / N ∧
          ε / 2 ≤ ‖stoppedProcess X τ u w - stoppedProcess X τ v w‖}).toReal +
        (2 * (2 * C0 + T * G) + T * G) * P.real {w | ρL m w < t}) := by
    intro m
    have hθin : ∀ w ∈ F, θ m w = min (τ w) (min (σ w) (min (ζ w)
        (min (ρL m w) (t : WithTop ℝ≥0)))) := fun w hw => by simp [hθdef, hw]
    have hθF : ∀ w, w ∉ F → θ m w = 0 := fun w hw => by simp [hθdef, hw]
    have hθτ : ∀ w, θ m w ≤ τ w := fun w => by
      by_cases hw : w ∈ F
      · rw [hθin w hw]; exact min_le_left _ _
      · rw [hθF w hw]; exact bot_le
    have hθt : ∀ w, θ m w ≤ t := fun w => by
      by_cases hw : w ∈ F
      · rw [hθin w hw]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _)))
      · rw [hθF w hw]; exact bot_le
    have hθσ : ∀ w ∈ F, θ m w ≤ σ w := fun w hw => by
      rw [hθin w hw]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hθζ : ∀ w ∈ F, θ m w ≤ ζ w := fun w hw => by
      rw [hθin w hw]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hθρ : ∀ w, θ m w ≤ ρL m w := fun w => by
      by_cases hw : w ∈ F
      · rw [hθin w hw]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))
      · rw [hθF w hw]; exact bot_le
    have hpl : ∀ (i : Fin d) (x x' : EuclideanSpace ℝ (Fin d)), |x i - x' i| ≤ ‖x - x'‖ :=
      fun i x x' => by
        rw [← Real.norm_eq_abs, ← PiLp.sub_apply]; exact PiLp.norm_apply_le _ i
    have hDB : ∀ w ∈ F, ∀ i (v : ℝ≥0), (v : WithTop ℝ≥0) ≤ θ m w →
        |B v w i - ∫ u in (0 : ℝ)..(v : ℝ), b (X u.toNNReal w) i| ≤
          ι + (if 0 < v then ‖B v w - Function.leftLim (fun u => B u w) v‖ else 0) := by
      intro w hw i v hv
      have hθe : θ m w ≤ diffusionExit (RB i) ι w :=
        (hθσ w hw).trans ((min_le_left _ _).trans (finset_inf_le _ (Finset.mem_univ i)))
      have h0 : ‖RB i 0 w‖ ≤ ι := by
        simp only [hRBdef, hIBdef, norm_single0, NNReal.coe_zero, intervalIntegral.integral_same,
          sub_zero]
        exact hw.1 i
      have h := disc_le (RB i) (hRBpath i) ι w v (hv.trans hθe) h0
      have e : ‖RB i v w‖ = |B v w i - ∫ u in (0 : ℝ)..(v : ℝ), b (X u.toNNReal w) i| :=
        norm_single0 _
      rw [← e]
      refine h.trans (add_le_add le_rfl ?_)
      split_ifs with hv0
      · exact jump_single (fun u => B u w) (fun x => x i) (hproj i) (hpl i)
          (fun u => IB i u w) (hIBc i w) v hv0 ((hBpath w).2 v hv0)
      · exact le_rfl
    have hDA : ∀ w ∈ F, ∀ i j (v : ℝ≥0), (v : WithTop ℝ≥0) ≤ θ m w →
        |A v w i j - ∫ u in (0 : ℝ)..(v : ℝ), a (X u.toNNReal w) i j| ≤
          ι + (if 0 < v then ‖A v w i j - Function.leftLim (fun u => A u w i j) v‖ else 0) := by
      intro w hw i j v hv
      have hinf : (Finset.univ.inf fun p : Fin d × Fin d => diffusionExit (RA p.1 p.2) ι w) ≤
          diffusionExit (RA i j) ι w := by
        have h := Finset.inf_le (f := fun p : Fin d × Fin d => diffusionExit (RA p.1 p.2) ι w)
          (Finset.mem_univ (i, j))
        dsimp only at h
        exact h
      have hσle : σ w ≤ (Finset.univ.inf fun p : Fin d × Fin d => diffusionExit (RA p.1 p.2) ι w) :=
        min_le_right _ _
      have hθe : θ m w ≤ diffusionExit (RA i j) ι w := ((hθσ w hw).trans hσle).trans hinf
      have h0 : ‖RA i j 0 w‖ ≤ ι := by
        simp only [hRAdef, hIAdef, norm_single0, NNReal.coe_zero, intervalIntegral.integral_same,
          sub_zero]
        exact hw.2 i j
      have h := disc_le (RA i j) (hRApath i j) ι w v (hv.trans hθe) h0
      have e : ‖RA i j v w‖ = |A v w i j - ∫ u in (0 : ℝ)..(v : ℝ), a (X u.toNNReal w) i j| :=
        norm_single0 _
      rw [← e]
      refine h.trans (add_le_add le_rfl ?_)
      split_ifs with hv0
      · exact jump_single (fun u => A u w i j) (fun x => x) continuous_id
          (fun x x' => le_of_eq (Real.norm_eq_abs _).symm)
          (fun u => IA i j u w) (hIAc i j w) v hv0 ((hApath i j w).2 v hv0)
      · exact le_rfl
    have hgrid : ∀ w, ∀ k < N, ∀ v : ℝ≥0, gp s t N k ≤ v → v < gp s t N (k + 1) →
        (v : WithTop ℝ≥0) < θ m w → ‖X v w - X (gp s t N k) w‖ ≤ ε := by
      intro w k hk v h1 h2 h3
      by_cases hw : w ∈ F
      · have hk' : k ∈ Finset.range N := Finset.mem_range.2 hk
        have hlt : (v : WithTop ℝ≥0) < diffusionExit (V k) ε w :=
          lt_of_lt_of_le h3 ((hθζ w hw).trans
            (finset_inf_le (fun k => diffusionExit (V k) ε w) hk'))
        have h := norm_lt_of_lt_exit (V k) ε w v hlt
        have e : V k v w = X v w - X (gp s t N k) w := by
          simp only [hVdef, min_eq_left h2.le, min_eq_right h1]
        rw [e] at h; exact h.le
      · rw [hθF w hw] at h3; exact absurd h3 (not_lt.2 bot_le)
    have hsubC : ∀ (Y Z : ℝ≥0 → Ω → ℝ), HasCadlagPaths Y → HasCadlagPaths Z →
        HasCadlagPaths (fun t w => Y t w - Z t w) := fun Y Z hY hZ w =>
      ⟨fun u => ((hY w).1 u).sub ((hZ w).1 u), fun u hu => by
        obtain ⟨c1, h1⟩ := (hY w).2 u hu
        obtain ⟨c2, h2⟩ := (hZ w).2 u hu
        exact ⟨c1 - c2, h1.sub h2⟩⟩
    have hmulC : ∀ (Y Z : ℝ≥0 → Ω → ℝ), HasCadlagPaths Y → HasCadlagPaths Z →
        HasCadlagPaths (fun t w => Y t w * Z t w) := fun Y Z hY hZ w =>
      ⟨fun u => ((hY w).1 u).mul ((hZ w).1 u), fun u hu => by
        obtain ⟨c1, h1⟩ := (hY w).2 u hu
        obtain ⟨c2, h2⟩ := (hZ w).2 u hu
        exact ⟨c1 * c2, h1.mul h2⟩⟩
    have hMpath : ∀ i, HasCadlagPaths (fun t w => X t w i - B t w i) := fun i =>
      hsubC _ _ (hcomp X hXpath i) (hcomp B hBpath i)
    have hMMpath : ∀ i j, HasCadlagPaths
        (fun t w => (X t w i - B t w i) * (X t w j - B t w j) - A t w i j) := fun i j =>
      hsubC _ _ (hmulC _ _ (hMpath i) (hMpath j)) (hApath i j)
    have hMθ : ∀ i, Martingale (stoppedProcess (fun t w => X t w i - B t w i) (θ m)) ℱ P := by
      intro i
      have hle : θ m ≤ σM i m := fun w =>
        (hθρ w).trans ((min_le_left _ _).trans (finset_inf_le _ (Finset.mem_univ i)))
      have h := rightCont_martingale_stopped P ℱ
        (stoppedProcess (fun t w => X t w i - B t w i) (σM i m)) (hσMmart i m)
        (fun ω u => (stopped_cadlag (hMpath i) (σM i m) ω).1 u) (θ m) (hθST m)
      rwa [stoppedProcess_stoppedProcess_of_le_right hle] at h
    have hMMθ : ∀ i j, Martingale (stoppedProcess (fun t w => (X t w i - B t w i) *
        (X t w j - B t w j) - A t w i j) (θ m)) ℱ P := by
      intro i j
      have hle : θ m ≤ σMM i j m := fun w => by
        have h := Finset.inf_le (f := fun p : Fin d × Fin d => σMM p.1 p.2 m w)
          (Finset.mem_univ (i, j))
        dsimp only at h
        exact (hθρ w).trans ((min_le_right _ _).trans h)
      have h := rightCont_martingale_stopped P ℱ
        (stoppedProcess (fun t w => (X t w i - B t w i) * (X t w j - B t w j) - A t w i j)
          (σMM i j m)) (hσMMmart i j m)
        (fun ω u => (stopped_cadlag (hMMpath i j) (σMM i j m) ω).1 u) (θ m) (hθST m)
      rwa [stoppedProcess_stoppedProcess_of_le_right hle] at h
    have hPB : P.real {w | θ m w < min (τ w) (t : WithTop ℝ≥0)} ≤
        (∑ i, (P {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X (fun t w => B t w i)
            (fun x => b x i) t τ w}).toReal +
          ∑ i, ∑ j, (P {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X (fun t w => A t w i j)
            (fun x => a x i j) t τ w}).toReal) +
        (P {w | ∃ u v : ℝ≥0, u ≤ t ∧ v ≤ t ∧ dist u v ≤ ((t : ℝ) - s) / N ∧
          ε / 2 ≤ ‖stoppedProcess X τ u w - stoppedProcess X τ v w‖}).toReal +
        P.real {w | ρL m w < t} := by
      set SB : Fin d → Set Ω := fun i => {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X
        (fun t w => B t w i) (fun x => b x i) t τ w} with hSB
      set SA : Fin d → Fin d → Set Ω := fun i j => {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X
        (fun t w => A t w i j) (fun x => a x i j) t τ w} with hSA
      set So : Set Ω := {w | ∃ u v : ℝ≥0, u ≤ t ∧ v ≤ t ∧ dist u v ≤ ((t : ℝ) - s) / N ∧
          ε / 2 ≤ ‖stoppedProcess X τ u w - stoppedProcess X τ v w‖} with hSo
      have hBdisc : ∀ w i (u : ℝ≥0), u ≤ t → (u : WithTop ℝ≥0) ≤ τ w →
          ENNReal.ofReal |B u w i - ∫ v in (0 : ℝ)..(u : ℝ), b (X v.toNNReal w) i| ≤
            diffusionDiscrepancy X (fun t w => B t w i) (fun x => b x i) t τ w :=
        fun w i u h1 h2 => le_iSup (fun t' : {t' : ℝ≥0 // t' ≤ t ∧ (t' : WithTop ℝ≥0) ≤ τ w} =>
          ENNReal.ofReal |B t'.val w i - ∫ v in (0 : ℝ)..(t'.val : ℝ), b (X v.toNNReal w) i|)
          ⟨u, h1, h2⟩
      have hAdisc : ∀ w i j (u : ℝ≥0), u ≤ t → (u : WithTop ℝ≥0) ≤ τ w →
          ENNReal.ofReal |A u w i j - ∫ v in (0 : ℝ)..(u : ℝ), a (X v.toNNReal w) i j| ≤
            diffusionDiscrepancy X (fun t w => A t w i j) (fun x => a x i j) t τ w :=
        fun w i j u h1 h2 => le_iSup (fun t' : {t' : ℝ≥0 // t' ≤ t ∧
          (t' : WithTop ℝ≥0) ≤ τ w} => ENNReal.ofReal |A t'.val w i j -
            ∫ v in (0 : ℝ)..(t'.val : ℝ), a (X v.toNNReal w) i j|) ⟨u, h1, h2⟩
      have hsub : {w | θ m w < min (τ w) (t : WithTop ℝ≥0)} ⊆
          ((⋃ i ∈ (Finset.univ : Finset (Fin d)), SB i) ∪
            ⋃ i ∈ (Finset.univ : Finset (Fin d)), ⋃ j ∈ (Finset.univ : Finset (Fin d)), SA i j) ∪
            So ∪ {w | ρL m w < t} := by
        intro w hw'
        simp only [Set.mem_setOf_eq] at hw'
        by_cases hw : w ∈ F
        · rw [hθin w hw] at hw'
          have hcases : σ w < min (τ w) t ∨ ζ w < min (τ w) t ∨ ρL m w < min (τ w) t := by
            by_contra hc
            push Not at hc
            obtain ⟨h1, h2, h3⟩ := hc
            exact absurd hw' (not_lt.2 (le_min (min_le_left _ _)
              (le_min h1 (le_min h2 (le_min h3 (min_le_right _ _))))))
          have hut : ∀ u : ℝ≥0, (u : WithTop ℝ≥0) < min (τ w) t → u ≤ t ∧ (u : WithTop ℝ≥0) < τ w :=
            fun u hu => ⟨by exact_mod_cast (lt_min_iff.1 hu).2.le, (lt_min_iff.1 hu).1⟩
          rcases hcases with hσ | hζ | hρ
          · rcases min_lt_iff.1 hσ with h | h
            · obtain ⟨i, -, hi⟩ := Finset.inf_lt_iff.1 h
              refine Or.inl (Or.inl (Or.inl (Set.mem_biUnion (Finset.mem_univ i) ?_)))
              show ENNReal.ofReal ι ≤ _
              refine exit_disc (RB i) (hRBpath i) ι w _ hi _ fun u hu => ?_
              rw [show ‖RB i u w‖ = |B u w i - IB i u w| from norm_single0 _]
              exact hBdisc w i u (hut u hu).1 (hut u hu).2.le
            · obtain ⟨p, -, hp⟩ := Finset.inf_lt_iff.1 h
              refine Or.inl (Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_univ p.1)
                (Set.mem_biUnion (Finset.mem_univ p.2) ?_))))
              show ENNReal.ofReal ι ≤ _
              refine exit_disc (RA p.1 p.2) (hRApath p.1 p.2) ι w _ hp _ fun u hu => ?_
              rw [show ‖RA p.1 p.2 u w‖ = |A u w p.1 p.2 - IA p.1 p.2 u w| from norm_single0 _]
              exact hAdisc w p.1 p.2 u (hut u hu).1 (hut u hu).2.le
          · obtain ⟨k, -, hk⟩ := Finset.inf_lt_iff.1 hζ
            obtain ⟨u, hu, h⟩ := exit_half (V k) (hVpath k) ε hε w _ hk
            obtain ⟨hut', huτ⟩ := hut u hu
            refine Or.inl (Or.inr ⟨min u (gp s t N (k + 1)), min u (gp s t N k),
              (min_le_left _ _).trans hut', (min_le_left _ _).trans hut', ?_, ?_⟩)
            · have hg : (gp s t N k : ℝ) ≤ gp s t N (k + 1) := by
                exact_mod_cast gp_mono s t N (Nat.le_succ k)
              calc dist (min u (gp s t N (k + 1))) (min u (gp s t N k)) =
                    |min (u : ℝ) (gp s t N (k + 1)) - min (u : ℝ) (gp s t N k)| := by
                    rw [NNReal.dist_eq, NNReal.coe_min, NNReal.coe_min]
                _ ≤ max |(u : ℝ) - u| |(gp s t N (k + 1) : ℝ) - gp s t N k| :=
                    abs_min_sub_min_le_max _ _ _ _
                _ = (gp s t N (k + 1) : ℝ) - gp s t N k := by
                    rw [sub_self, abs_zero, abs_of_nonneg (sub_nonneg.2 hg)]
                    exact max_eq_right (sub_nonneg.2 hg)
                _ = _ := by rw [gp_succ_sub, NNReal.coe_sub hst]
            · have h1' : ((min u (gp s t N (k + 1)) : ℝ≥0) : WithTop ℝ≥0) ≤ τ w :=
                (WithTop.coe_le_coe.2 (min_le_left _ _)).trans huτ.le
              have h2' : ((min u (gp s t N k) : ℝ≥0) : WithTop ℝ≥0) ≤ τ w :=
                (WithTop.coe_le_coe.2 (min_le_left _ _)).trans huτ.le
              rw [stopped_of_le X τ w _ h1', stopped_of_le X τ w _ h2']
              exact h
          · exact Or.inr (lt_of_lt_of_le hρ (min_le_right _ _))
        · have hnot : ¬ (∀ i, |B 0 w i| ≤ ι) ∨ ¬ (∀ i j, |A 0 w i j| ≤ ι) := by
            by_contra hc
            push Not at hc
            exact hw ⟨hc.1, hc.2⟩
          rcases hnot with h | h
          · push Not at h
            obtain ⟨i, hi⟩ := h
            refine Or.inl (Or.inl (Or.inl (Set.mem_biUnion (Finset.mem_univ i) ?_)))
            show ENNReal.ofReal ι ≤ _
            refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hBdisc w i 0 bot_le bot_le)
            simp only [NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
            exact hi.le
          · push Not at h
            obtain ⟨i, j, hij⟩ := h
            refine Or.inl (Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_univ i)
              (Set.mem_biUnion (Finset.mem_univ j) ?_))))
            show ENNReal.ofReal ι ≤ _
            refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hAdisc w i j 0 bot_le bot_le)
            simp only [NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
            exact hij.le
      calc P.real {w | θ m w < min (τ w) (t : WithTop ℝ≥0)} ≤ P.real
            (((⋃ i ∈ (Finset.univ : Finset (Fin d)), SB i) ∪
              ⋃ i ∈ (Finset.univ : Finset (Fin d)), ⋃ j ∈ (Finset.univ : Finset (Fin d)),
                SA i j) ∪ So ∪ {w | ρL m w < t}) := measureReal_mono hsub
        _ ≤ (P.real ((⋃ i ∈ (Finset.univ : Finset (Fin d)), SB i) ∪
              ⋃ i ∈ (Finset.univ : Finset (Fin d)), ⋃ j ∈ (Finset.univ : Finset (Fin d)),
                SA i j) + P.real So) + P.real {w | ρL m w < t} :=
            (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
        _ ≤ ((∑ i, P.real (SB i) + ∑ i, ∑ j, P.real (SA i j)) + P.real So) +
              P.real {w | ρL m w < t} := by
            refine add_le_add (add_le_add ((measureReal_union_le _ _).trans
              (add_le_add (measureReal_biUnion_finset_le _ _)
                ((measureReal_biUnion_finset_le _ _).trans
                  (Finset.sum_le_sum fun i _ => measureReal_biUnion_finset_le _ _)))) le_rfl)
              le_rfl
        _ = _ := rfl
    have hkb := key_bound a b ha hb P X B A ℱ hXad hBad hAad hXpath hBpath hApath r f hf ρ hρr
      hvan C0 C1 C2 Cb Ca G hC0 hC1 hC2 hCb hCa hG ε ω1 ω2 hε hω1 hω2 hCbp hCap hω1p s t hst N
      hN ι hι H hH CH hCH hJX hJB hJA (θ m) (hθST m) hθτ hθt F hF hθF hDB hDA hgrid hMθ hMMθ _
      hPB
    refine hkb.trans (le_of_eq ?_)
    simp only [k2err, hTdef]
    ring
  have hlim : Tendsto (fun m => CH * (k2err d C0 C1 C2 Cb Ca G ω1 ω2 ε r ρ T N ι
        (expectedStoppedMaxJump P X 2 t τ).toReal
        (expectedStoppedMaxJump P B 2 t τ).toReal
        (∑ i, ∑ j, (expectedStoppedMaxJump P (fun t w => A t w i j) 1 t τ).toReal)
        (∑ i, (P {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X (fun t w => B t w i)
            (fun x => b x i) t τ w}).toReal +
          ∑ i, ∑ j, (P {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X (fun t w => A t w i j)
            (fun x => a x i j) t τ w}).toReal)
        (P {w | ∃ u v : ℝ≥0, u ≤ t ∧ v ≤ t ∧ dist u v ≤ ((t : ℝ) - s) / N ∧
          ε / 2 ≤ ‖stoppedProcess X τ u w - stoppedProcess X τ v w‖}).toReal +
        (2 * (2 * C0 + T * G) + T * G) * P.real {w | ρL m w < t})) atTop
      (𝓝 (CH * (k2err d C0 C1 C2 Cb Ca G ω1 ω2 ε r ρ T N ι
        (expectedStoppedMaxJump P X 2 t τ).toReal
        (expectedStoppedMaxJump P B 2 t τ).toReal
        (∑ i, ∑ j, (expectedStoppedMaxJump P (fun t w => A t w i j) 1 t τ).toReal)
        (∑ i, (P {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X (fun t w => B t w i)
            (fun x => b x i) t τ w}).toReal +
          ∑ i, ∑ j, (P {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X (fun t w => A t w i j)
            (fun x => a x i j) t τ w}).toReal)
        (P {w | ∃ u v : ℝ≥0, u ≤ t ∧ v ≤ t ∧ dist u v ≤ ((t : ℝ) - s) / N ∧
          ε / 2 ≤ ‖stoppedProcess X τ u w - stoppedProcess X τ v w‖}).toReal + 0))) := by
    refine tendsto_const_nhds.mul (tendsto_const_nhds.add ?_)
    simpa using (tendsto_const_nhds (x := 2 * (2 * C0 + T * G) + T * G)).mul hρlim
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim key

