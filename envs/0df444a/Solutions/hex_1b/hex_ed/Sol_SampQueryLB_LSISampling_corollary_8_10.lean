-- Prove2me | solution 1 for SampQueryLB.LSISampling.corollary_8_10
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T11:50:40.324001+00:00
-- url     : https://prove2.me/submissions/e5a12152-35ed-4d28-8351-6af2cd47f1e2

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
import Theorems.hex_09.hex_3c.Thm_SampQueryLB_LSISampling_lemma_8_2
import Theorems.hex_66.hex_d2.Thm_SampQueryLB_LSISampling_proposition_8_8
import Theorems.hex_87.hex_7f.Thm_SampQueryLB_LSISampling_proposition_8_9

/-!
# Corollary 8.10 — cap separation

For `t ≥ 4`, `d ≥ D t⁴`, an algorithm making at most `q` queries on every `V_u`, and `U` uniform
on the sphere,
`E_U TV(ρ_U, π_U) ≥ E_U[π_U(T_U) - ρ_U(T_U)] > 0.55 - (1.002 q + 1) p_d(t)`.

The proof is a reduction to Proposition 8.8 (`E_U ρ_U(T_U) ≤ (1.002 q + 1) p_d(t)`),
Proposition 8.9 (`π_u(T_u) > 0.55`) and Lemma 8.2 (continuity and bounds of the hinge).

The work beyond the two propositions is measurability in the hidden direction, which the Bochner
integral over the sphere requires:

* `(u, y) ↦ V_u(y)` is jointly continuous, hence the oracle `(u, y) ↦ (V_u(y), ∇V_u(y))` is
  jointly Borel (measurability of the derivative of a continuous family);
* by induction on the rounds the history, the stopping events and the output of the run on `V_u`
  are jointly measurable in `(u, x_init, ω)`, so `u ↦ ρ_u(T_u)` is measurable;
* `u ↦ π_u(T_u)` is measurable as an integral depending on a parameter.

The first inequality of the statement is `π(T) - ρ(T) ≤ TV(ρ, π)` for finite measures, integrated.
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.LSISampling.CapSeparation

open SampQueryLB.LSISampling

variable {d : ℕ}

/-! ## The run of an algorithm on a family of potentials -/

theorem history_succ (A : WarmAlgorithm d) (V : Point d → ℝ) (x : Point d) (w : ℝ) (t : ℕ) :
    A.history V x w (t + 1) = fun i : Fin (t + 1) =>
      if h : (i : ℕ) < t then A.history V x w t ⟨i, h⟩
      else (A.query t ((x, w), A.history V x w t),
        firstOrderReply V (A.query t ((x, w), A.history V x w t))) := rfl

/-- The output of a run that stops for the first time after `n` rounds. -/
theorem output_eq_of_firstStop (A : WarmAlgorithm d) {V : Point d → ℝ} {p : Point d × ℝ} {n : ℕ}
    (h1 : A.Stops V p.1 p.2 n) (h2 : ∀ k < n, ¬A.Stops V p.1 p.2 k) :
    A.output V p.1 p.2 = A.out n (p, A.history V p.1 p.2 n) := by
  classical
  have hex : ∃ t, A.Stops V p.1 p.2 t := ⟨n, h1⟩
  have hfind : Nat.find hex = n := (Nat.find_eq_iff hex).mpr ⟨h1, h2⟩
  unfold WarmAlgorithm.output
  rw [dif_pos hex, hfind]

theorem output_eq_zero (A : WarmAlgorithm d) {V : Point d → ℝ} {p : Point d × ℝ}
    (h : ¬∃ t, A.Stops V p.1 p.2 t) : A.output V p.1 p.2 = 0 := by
  classical
  unfold WarmAlgorithm.output
  rw [dif_neg h]

section Param

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If the oracle reply is jointly measurable in the parameter and the query, then the history
of `k` rounds is jointly measurable in the parameter, the initial sample and the seed. -/
theorem measurable_history_param (A : WarmAlgorithm d) {V : Ω → Point d → ℝ}
    (hR : Measurable (fun z : Ω × Point d => firstOrderReply (V z.1) z.2)) (k : ℕ) :
    Measurable (fun z : Ω × (Point d × ℝ) => A.history (V z.1) z.2.1 z.2.2 k) := by
  induction k with
  | zero => exact measurable_pi_iff.mpr fun i => i.elim0
  | succ k ih =>
    have hq : Measurable (fun z : Ω × (Point d × ℝ) =>
        A.query k (z.2, A.history (V z.1) z.2.1 z.2.2 k)) :=
      (A.query_measurable k).comp (measurable_snd.prodMk ih)
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : (i : ℕ) < k
    · have e : (fun z : Ω × (Point d × ℝ) => A.history (V z.1) z.2.1 z.2.2 (k + 1) i) =
          fun z => A.history (V z.1) z.2.1 z.2.2 k ⟨i, hi⟩ := by
        funext z
        rw [history_succ]
        exact dif_pos hi
      rw [e]
      exact (measurable_pi_apply _).comp ih
    · have e : (fun z : Ω × (Point d × ℝ) => A.history (V z.1) z.2.1 z.2.2 (k + 1) i) =
          fun z => (A.query k (z.2, A.history (V z.1) z.2.1 z.2.2 k),
            firstOrderReply (V z.1) (A.query k (z.2, A.history (V z.1) z.2.1 z.2.2 k))) := by
        funext z
        rw [history_succ]
        exact dif_neg hi
      rw [e]
      exact hq.prodMk (hR.comp (measurable_fst.prodMk hq))

theorem measurableSet_stops_param (A : WarmAlgorithm d) {V : Ω → Point d → ℝ}
    (hR : Measurable (fun z : Ω × Point d => firstOrderReply (V z.1) z.2)) (k : ℕ) :
    MeasurableSet {z : Ω × (Point d × ℝ) | A.Stops (V z.1) z.2.1 z.2.2 k} :=
  (measurable_snd.prodMk (measurable_history_param A hR k)) (A.stop_measurable k)

/-- The parameters and randomness for which the run stops for the first time after `n` rounds. -/
def firstStop (A : WarmAlgorithm d) (V : Ω → Point d → ℝ) (n : ℕ) : Set (Ω × (Point d × ℝ)) :=
  {z | A.Stops (V z.1) z.2.1 z.2.2 n ∧ ∀ k < n, ¬A.Stops (V z.1) z.2.1 z.2.2 k}

theorem measurableSet_firstStop (A : WarmAlgorithm d) {V : Ω → Point d → ℝ}
    (hR : Measurable (fun z : Ω × Point d => firstOrderReply (V z.1) z.2)) (n : ℕ) :
    MeasurableSet (firstStop A V n) := by
  have e : firstStop A V n = {z : Ω × (Point d × ℝ) | A.Stops (V z.1) z.2.1 z.2.2 n} ∩
      ⋂ k ∈ Finset.range n, {z : Ω × (Point d × ℝ) | A.Stops (V z.1) z.2.1 z.2.2 k}ᶜ := by
    ext z
    simp [firstStop]
  rw [e]
  exact (measurableSet_stops_param A hR n).inter
    (Finset.measurableSet_biInter _ fun k _ => (measurableSet_stops_param A hR k).compl)

/-- The output is jointly measurable in the parameter, the initial sample and the seed. -/
theorem measurable_output_param (A : WarmAlgorithm d) {V : Ω → Point d → ℝ}
    (hR : Measurable (fun z : Ω × Point d => firstOrderReply (V z.1) z.2)) :
    Measurable (fun z : Ω × (Point d × ℝ) => A.output (V z.1) z.2.1 z.2.2) := by
  intro S hS
  have hout : ∀ n, Measurable (fun z : Ω × (Point d × ℝ) =>
      A.out n (z.2, A.history (V z.1) z.2.1 z.2.2 n)) :=
    fun n => (A.out_measurable n).comp (measurable_snd.prodMk (measurable_history_param A hR n))
  have e : (fun z : Ω × (Point d × ℝ) => A.output (V z.1) z.2.1 z.2.2) ⁻¹' S =
      (⋃ n : ℕ, firstStop A V n ∩
          (fun z : Ω × (Point d × ℝ) => A.out n (z.2, A.history (V z.1) z.2.1 z.2.2 n)) ⁻¹' S) ∪
        ((⋂ n : ℕ, {z : Ω × (Point d × ℝ) | A.Stops (V z.1) z.2.1 z.2.2 n}ᶜ) ∩
          {_z : Ω × (Point d × ℝ) | (0 : Point d) ∈ S}) := by
    ext z
    constructor
    · intro hz
      have hz' : A.output (V z.1) z.2.1 z.2.2 ∈ S := hz
      by_cases hex : ∃ n, A.Stops (V z.1) z.2.1 z.2.2 n
      · left
        classical
        have h1 := Nat.find_spec hex
        have h2 : ∀ k < Nat.find hex, ¬A.Stops (V z.1) z.2.1 z.2.2 k :=
          fun k hk => Nat.find_min hex hk
        rw [output_eq_of_firstStop A h1 h2] at hz'
        exact Set.mem_iUnion.mpr ⟨Nat.find hex, ⟨h1, h2⟩, hz'⟩
      · right
        rw [output_eq_zero A hex] at hz'
        exact ⟨Set.mem_iInter.mpr fun n hn => hex ⟨n, hn⟩, hz'⟩
    · rintro (hz | ⟨hz1, hz2⟩)
      · obtain ⟨n, ⟨h1, h2⟩, h3⟩ := Set.mem_iUnion.mp hz
        show A.output (V z.1) z.2.1 z.2.2 ∈ S
        rw [output_eq_of_firstStop A h1 h2]
        exact h3
      · show A.output (V z.1) z.2.1 z.2.2 ∈ S
        have hne : ¬∃ n, A.Stops (V z.1) z.2.1 z.2.2 n := fun ⟨n, hn⟩ => Set.mem_iInter.mp hz1 n hn
        rw [output_eq_zero A hne]
        exact hz2
  rw [e]
  exact (MeasurableSet.iUnion fun n => (measurableSet_firstStop A hR n).inter (hout n hS)).union
    ((MeasurableSet.iInter fun n => (measurableSet_stops_param A hR n).compl).inter
      (MeasurableSet.const _))

theorem seedLaw_isProbabilityMeasure : IsProbabilityMeasure seedLaw := by
  constructor
  unfold seedLaw
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp

/-- For each parameter the output is a measurable function of the randomness, so its law is a
probability measure. -/
theorem outputLaw_isProbabilityMeasure (A : WarmAlgorithm d) {V : Ω → Point d → ℝ}
    (hR : Measurable (fun z : Ω × Point d => firstOrderReply (V z.1) z.2))
    (ν₀ : Measure (Point d)) [IsProbabilityMeasure ν₀] (a : Ω) :
    IsProbabilityMeasure (outputLaw A (V a) ν₀) := by
  have := seedLaw_isProbabilityMeasure
  have hm : Measurable (fun p : Point d × ℝ => A.output (V a) p.1 p.2) :=
    (measurable_output_param A hR).comp (measurable_const.prodMk measurable_id)
  unfold outputLaw
  exact Measure.isProbabilityMeasure_map hm.aemeasurable

/-- The probability that the output lies in a set depending measurably on the parameter is a
measurable function of the parameter. -/
theorem measurable_outputLaw_param (A : WarmAlgorithm d) {V : Ω → Point d → ℝ}
    (hR : Measurable (fun z : Ω × Point d => firstOrderReply (V z.1) z.2))
    (ν₀ : Measure (Point d)) [IsProbabilityMeasure ν₀] {T : Ω → Set (Point d)}
    (hT : MeasurableSet {z : Ω × Point d | z.2 ∈ T z.1}) :
    Measurable (fun a : Ω => outputLaw A (V a) ν₀ (T a)) := by
  have := seedLaw_isProbabilityMeasure
  have hout := measurable_output_param A hR
  have hE : MeasurableSet {z : Ω × (Point d × ℝ) | A.output (V z.1) z.2.1 z.2.2 ∈ T z.1} :=
    (measurable_fst.prodMk hout) hT
  have e : (fun a : Ω => outputLaw A (V a) ν₀ (T a)) = fun a => (ν₀.prod seedLaw)
      (Prod.mk a ⁻¹' {z : Ω × (Point d × ℝ) | A.output (V z.1) z.2.1 z.2.2 ∈ T z.1}) := by
    funext a
    have hm : Measurable (fun p : Point d × ℝ => A.output (V a) p.1 p.2) :=
      hout.comp (measurable_const.prodMk measurable_id)
    have hTa : MeasurableSet (T a) :=
      (measurable_const.prodMk measurable_id : Measurable (fun y : Point d => (a, y))) hT
    unfold outputLaw
    rw [Measure.map_apply hm hTa]
    rfl
  rw [e]
  exact measurable_measure_prodMk_left hE

end Param

/-- The first-order oracle of a jointly continuous family of potentials is jointly Borel
measurable in the parameter and the query. -/
theorem measurable_reply_param {V : Point d → Point d → ℝ}
    (hV : Continuous (fun p : Point d × Point d => V p.1 p.2)) :
    Measurable (fun p : Point d × Point d => firstOrderReply (V p.1) p.2) := by
  unfold firstOrderReply
  refine hV.measurable.prodMk ?_
  have h : (fun p : Point d × Point d => gradient (V p.1) p.2) =
      fun p => (InnerProductSpace.toDual ℝ (Point d)).symm (fderiv ℝ (V p.1) p.2) := rfl
  rw [h]
  exact (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.measurable.comp
    (measurable_fderiv_with_param ℝ (f := V) hV)

/-! ## The hidden-cap potentials as a jointly continuous family -/

theorem lat_eq (d : ℕ) (u x : Point d) : lat d u x = Real.sqrt d * (⟪u, x⟫ / ‖x‖) := by
  unfold lat
  split_ifs with h
  · simp [h]
  · rw [mul_div_assoc]

theorem measurable_lat_comp {α : Type*} [MeasurableSpace α] {f g : α → Point d}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a => lat d (f a) (g a)) := by
  have h : (fun a => lat d (f a) (g a)) = fun a => Real.sqrt d * (⟪f a, g a⟫ / ‖g a‖) :=
    funext fun a => lat_eq d _ _
  rw [h]
  exact measurable_const.mul ((hf.inner hg).div hg.norm)

theorem measurable_lat (d : ℕ) (u : Point d) : Measurable (lat d u) :=
  measurable_lat_comp measurable_const measurable_id

theorem measurableSet_capSet (d : ℕ) (t : ℝ) (u : Point d) : MeasurableSet (capSet d t u) :=
  measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_lat d u))

theorem chi_eq_zero {χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {r : ℝ} (hr : r ≤ 1 / 2) : χ r = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have h1 := (hχ.support h).1
  linarith

/-- The perturbation is jointly continuous in the direction and the point: away from the origin
the latitude is, and near the origin the cutoff vanishes. -/
theorem continuous_capBump {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} (hd : 1 ≤ d)
    (hcont : Continuous (hinge ϱ t)) :
    Continuous (fun p : Point d × Point d => capBump ϱ χ d t p.1 p.2) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, x₀⟩
  by_cases hx : x₀ = 0
  · subst hx
    have hopen : IsOpen {p : Point d × Point d | ‖p.2‖ < Real.sqrt d / 2} :=
      isOpen_lt continuous_snd.norm continuous_const
    have hmem : ((u₀, 0) : Point d × Point d) ∈
        {p : Point d × Point d | ‖p.2‖ < Real.sqrt d / 2} := by
      show ‖(0 : Point d)‖ < Real.sqrt d / 2
      rw [norm_zero]
      positivity
    have hev : (fun _ : Point d × Point d => (0 : ℝ)) =ᶠ[𝓝 (u₀, 0)]
        fun p => capBump ϱ χ d t p.1 p.2 := by
      filter_upwards [hopen.mem_nhds hmem] with p hp
      have hp' : ‖p.2‖ < Real.sqrt d / 2 := hp
      have hr : ‖p.2‖ / Real.sqrt d ≤ 1 / 2 := by
        rw [div_le_iff₀ hsd]
        linarith
      unfold capBump
      rw [chi_eq_zero hχ hr, zero_mul]
    exact continuousAt_const.congr hev
  · have h1 : ContinuousAt (fun p : Point d × Point d => χ (‖p.2‖ / Real.sqrt d)) (u₀, x₀) :=
      (hχ.smooth.continuous.comp (continuous_snd.norm.div_const _)).continuousAt
    have h2 : ContinuousAt (fun p : Point d × Point d => lat d p.1 p.2) (u₀, x₀) := by
      have e : (fun p : Point d × Point d => lat d p.1 p.2) =
          fun p => Real.sqrt d * (⟪p.1, p.2⟫ / ‖p.2‖) := funext fun p => lat_eq d _ _
      rw [e]
      exact continuousAt_const.mul
        ((continuous_fst.inner continuous_snd).continuousAt.div continuous_snd.norm.continuousAt
          (norm_ne_zero_iff.mpr hx))
    exact h1.mul (hcont.continuousAt.comp h2)

theorem continuous_capV {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} (hd : 1 ≤ d)
    (hcont : Continuous (hinge ϱ t)) :
    Continuous (fun p : Point d × Point d => capV ϱ χ d t p.1 p.2) := by
  have hB : Continuous (fun p : Point d × Point d => baseB d p.2) := by
    unfold baseB
    exact continuous_const.mul (continuous_snd.norm.pow 2)
  exact hB.sub (continuous_capBump hχ hd hcont)

/-- The oracle of `V_u` is jointly measurable in the direction `u ∈ S^{d-1}` and the query. -/
theorem measurable_reply_sphere {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} (hd : 1 ≤ d)
    (hcont : Continuous (hinge ϱ t)) :
    Measurable (fun z : Metric.sphere (0 : Point d) 1 × Point d =>
      firstOrderReply (capV ϱ χ d t (z.1 : Point d)) z.2) := by
  have h := measurable_reply_param (V := capV ϱ χ d t) (continuous_capV hχ hd hcont)
  have hpair : Measurable (fun z : Metric.sphere (0 : Point d) 1 × Point d =>
      (((z.1 : Point d), z.2) : Point d × Point d)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have h2 := h.comp hpair
  exact h2

/-! ## The base measure `γ_0` and the targets `π_u` -/

theorem integral_exp_neg_sq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x : Point d, Real.exp (-b * ‖x‖ ^ 2) = (Real.pi / b) ^ ((d : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]

theorem integrable_exp_neg_sq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Point d => Real.exp (-b * ‖x‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_neg_sq d hb]
  positivity

theorem exp_neg_baseB (d : ℕ) :
    (fun x : Point d => Real.exp (-baseB d x)) = fun x => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) := by
  funext x
  unfold baseB
  rw [neg_mul]

theorem partition_baseB (d : ℕ) :
    partition (baseB d) = ENNReal.ofReal ((Real.pi / (3 / 4)) ^ ((d : ℝ) / 2)) := by
  have hI : Integrable (fun x : Point d => Real.exp (-baseB d x)) := by
    rw [exp_neg_baseB]
    exact integrable_exp_neg_sq d (by norm_num)
  have h : ENNReal.ofReal (∫ x : Point d, Real.exp (-baseB d x)) = partition (baseB d) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    rfl
  rw [← h, exp_neg_baseB, integral_exp_neg_sq d (by norm_num)]

theorem gamma0_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (gamma0 d) := by
  have hpos : (0 : ℝ) < (Real.pi / (3 / 4)) ^ ((d : ℝ) / 2) := by positivity
  have h0 : partition (baseB d) ≠ 0 := by
    rw [partition_baseB]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have htop : partition (baseB d) ≠ ⊤ := by
    rw [partition_baseB]
    exact ENNReal.ofReal_ne_top
  constructor
  unfold gamma0 gibbs
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

theorem measurable_capBump_param {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ}
    (hcont : Continuous (hinge ϱ t)) :
    Measurable (fun p : Point d × Point d => capBump ϱ χ d t p.1 p.2) := by
  unfold capBump
  exact (hχ.smooth.continuous.measurable.comp (measurable_snd.norm.div_const _)).mul
    (hcont.measurable.comp (measurable_lat_comp measurable_fst measurable_snd))

theorem integrable_exp_capBump {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} (u : Point d)
    (hcont : Continuous (hinge ϱ t))
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2) :
    Integrable (fun x => Real.exp (capBump ϱ χ d t u x)) (gamma0 d) := by
  have := gamma0_isProbabilityMeasure d
  have hm : Measurable (capBump ϱ χ d t u) := by
    unfold capBump
    exact (hχ.smooth.continuous.measurable.comp (measurable_norm.div_const _)).mul
      (hcont.measurable.comp (measurable_lat d u))
  refine Integrable.of_bound (Real.measurable_exp.comp hm).aestronglyMeasurable
    (Real.exp (4 * t ^ 2)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  unfold capBump
  exact le_trans (mul_le_of_le_one_left (hh _).1 (hχ.range _).2) (hh _).2

theorem one_le_capZ {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} (u : Point d)
    (hcont : Continuous (hinge ϱ t))
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2) : 1 ≤ capZ ϱ χ d t u := by
  have := gamma0_isProbabilityMeasure d
  have hb0 : ∀ x, 0 ≤ capBump ϱ χ d t u x := fun x => mul_nonneg (hχ.range _).1 (hh _).1
  unfold capZ
  calc (1 : ℝ) = ∫ _x : Point d, (1 : ℝ) ∂gamma0 d := by
        rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ x, Real.exp (capBump ϱ χ d t u x) ∂gamma0 d :=
        integral_mono (integrable_const _) (integrable_exp_capBump hχ u hcont hh)
          fun x => Real.one_le_exp (hb0 x)

/-- `π_u` is a probability measure. -/
theorem capPi_isProbabilityMeasure {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} (u : Point d)
    (hcont : Continuous (hinge ϱ t))
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2) :
    IsProbabilityMeasure (capPi ϱ χ d t u) := by
  have hI := integrable_exp_capBump hχ u hcont hh
  have hZ0 : 0 < capZ ϱ χ d t u := lt_of_lt_of_le one_pos (one_le_capZ hχ u hcont hh)
  have hZ : ∫ x, Real.exp (capBump ϱ χ d t u x) ∂gamma0 d = capZ ϱ χ d t u := rfl
  constructor
  unfold capPi
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hI.div_const _)
      (ae_of_all _ fun x => (div_pos (Real.exp_pos _) hZ0).le),
    integral_div, hZ, div_self hZ0.ne', ENNReal.ofReal_one]

/-- `u ↦ π_u(T_u)` is measurable. -/
theorem measurable_capPi_capSet {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ}
    (hcont : Continuous (hinge ϱ t)) :
    Measurable (fun u : Point d => capPi ϱ χ d t u (capSet d t u)) := by
  have := gamma0_isProbabilityMeasure d
  have hlat : Measurable (fun p : Point d × Point d => lat d p.1 p.2) :=
    measurable_lat_comp measurable_fst measurable_snd
  have hb := measurable_capBump_param (d := d) hχ hcont
  have hZ : Measurable (fun u : Point d => capZ ϱ χ d t u) := by
    unfold capZ
    exact ((Real.measurable_exp.comp hb).stronglyMeasurable.integral_prod_right').measurable
  have hS : MeasurableSet {p : Point d × Point d | t ≤ |lat d p.1 p.2|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hlat)
  have hG : Measurable (({p : Point d × Point d | t ≤ |lat d p.1 p.2|}).indicator
      (fun p : Point d × Point d =>
        ENNReal.ofReal (Real.exp (capBump ϱ χ d t p.1 p.2) / capZ ϱ χ d t p.1))) :=
    (((Real.measurable_exp.comp hb).div (hZ.comp measurable_fst)).ennreal_ofReal).indicator hS
  have e : (fun u : Point d => capPi ϱ χ d t u (capSet d t u)) = fun u =>
      ∫⁻ x, ({p : Point d × Point d | t ≤ |lat d p.1 p.2|}).indicator
        (fun p : Point d × Point d =>
          ENNReal.ofReal (Real.exp (capBump ϱ χ d t p.1 p.2) / capZ ϱ χ d t p.1)) (u, x)
        ∂gamma0 d := by
    funext u
    unfold capPi
    rw [withDensity_apply _ (measurableSet_capSet d t u),
      ← lintegral_indicator (measurableSet_capSet d t u)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ capSet d t u
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem
        (show (u, x) ∈ {p : Point d × Point d | t ≤ |lat d p.1 p.2|} from hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem
        (show (u, x) ∉ {p : Point d × Point d | t ≤ |lat d p.1 p.2|} from hx)]
  rw [e]
  exact hG.lintegral_prod_right'

/-! ## The uniform law on the sphere -/

theorem sphereUnif_isProbabilityMeasure (hd : 1 ≤ d) : IsProbabilityMeasure (sphereUnif d) := by
  have hnt : Nontrivial (Point d) := by
    refine ⟨⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), 0, fun h => ?_⟩⟩
    have h1 : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 := by simp
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  unfold sphereUnif
  exact cond_isProbabilityMeasure (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))

/-! ## Total variation and integrals -/

theorem sub_le_tvDist {E : Type*} [MeasurableSpace E] (μ ν : Measure E) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {s : Set E} (hs : MeasurableSet s) :
    ν.real s - μ.real s ≤ tvDist μ ν := by
  have hb : BddAbove (Set.range fun s : {s : Set E // MeasurableSet s} =>
      |μ.real s.1 - ν.real s.1|) := by
    refine ⟨μ.real Set.univ + ν.real Set.univ, ?_⟩
    rintro _ ⟨s, rfl⟩
    have h1 : μ.real s.1 ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    have h2 : ν.real s.1 ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
    have h3 : 0 ≤ μ.real s.1 := measureReal_nonneg
    have h4 : 0 ≤ ν.real s.1 := measureReal_nonneg
    show |μ.real s.1 - ν.real s.1| ≤ μ.real Set.univ + ν.real Set.univ
    rw [abs_le]
    constructor <;> linarith
  calc ν.real s - μ.real s ≤ |μ.real s - ν.real s| := by
        rw [abs_sub_comm]
        exact le_abs_self _
    _ ≤ tvDist μ ν := le_ciSup hb ⟨s, hs⟩

theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) : ENNReal.ofReal (∫ a, g a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂μ := by
  by_cases hg : Integrable g μ
  · have h1 : ∫ a, g a ∂μ ≤ ∫ a, max (g a) 0 ∂μ :=
      integral_mono hg hg.pos_part fun a => le_max_left _ _
    have h2 : ENNReal.ofReal (∫ a, max (g a) 0 ∂μ) = ∫⁻ a, ENNReal.ofReal (max (g a) 0) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hg.pos_part (ae_of_all _ fun a => le_max_right _ _)
    have h3 : ∀ a, ENNReal.ofReal (max (g a) 0) = ENNReal.ofReal (g a) := by
      intro a
      rcases le_total 0 (g a) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    calc ENNReal.ofReal (∫ a, g a ∂μ) ≤ ENNReal.ofReal (∫ a, max (g a) 0 ∂μ) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ∫⁻ a, ENNReal.ofReal (max (g a) 0) ∂μ := h2
      _ = ∫⁻ a, ENNReal.ofReal (g a) ∂μ := lintegral_congr h3
  · rw [integral_undef hg, ENNReal.ofReal_zero]
    exact zero_le

/-! ## The cap separation -/

/-- Corollary 8.10 for one pair `(t, d)`, from the bound on the output (Proposition 8.8) and the
bound on the target (Proposition 8.9). -/
theorem main_step {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} (hd : 1 ≤ d)
    (hcont : Continuous (hinge ϱ t))
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2)
    (A : WarmAlgorithm d) (ν₀ : Measure (Point d)) [IsProbabilityMeasure ν₀] {c : ℝ} (hc : 0 ≤ c)
    (h88 : ∫⁻ u, outputLaw A (capV ϱ χ d t (u : Point d)) ν₀ (capSet d t (u : Point d))
      ∂sphereUnif d ≤ ENNReal.ofReal c)
    (h89 : ∀ u : Point d, ‖u‖ = 1 → 0.55 < (capPi ϱ χ d t u).real (capSet d t u)) :
    0.55 - c <
        ∫ u, ((capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) -
          (outputLaw A (capV ϱ χ d t (u : Point d)) ν₀).real (capSet d t (u : Point d)))
          ∂sphereUnif d ∧
      ENNReal.ofReal (∫ u, ((capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) -
          (outputLaw A (capV ϱ χ d t (u : Point d)) ν₀).real (capSet d t (u : Point d)))
          ∂sphereUnif d) ≤
        ∫⁻ u, ENNReal.ofReal (tvDist (outputLaw A (capV ϱ χ d t (u : Point d)) ν₀)
          (capPi ϱ χ d t (u : Point d))) ∂sphereUnif d := by
  have := sphereUnif_isProbabilityMeasure hd
  have hR := measurable_reply_sphere (ϱ := ϱ) hχ (t := t) hd hcont
  have hTset : MeasurableSet
      {z : Metric.sphere (0 : Point d) 1 × Point d | z.2 ∈ capSet d t (z.1 : Point d)} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      (measurable_lat_comp (measurable_subtype_coe.comp measurable_fst) measurable_snd))
  have hρm : Measurable (fun u : Metric.sphere (0 : Point d) 1 =>
      outputLaw A (capV ϱ χ d t (u : Point d)) ν₀ (capSet d t (u : Point d))) :=
    measurable_outputLaw_param A
      (V := fun u : Metric.sphere (0 : Point d) 1 => capV ϱ χ d t (u : Point d)) hR ν₀
      (T := fun u : Metric.sphere (0 : Point d) 1 => capSet d t (u : Point d)) hTset
  have hπm : Measurable (fun u : Metric.sphere (0 : Point d) 1 =>
      capPi ϱ χ d t (u : Point d) (capSet d t (u : Point d))) :=
    (measurable_capPi_capSet hχ hcont).comp measurable_subtype_coe
  have hρP : ∀ u : Metric.sphere (0 : Point d) 1,
      IsProbabilityMeasure (outputLaw A (capV ϱ χ d t (u : Point d)) ν₀) :=
    fun u => outputLaw_isProbabilityMeasure A
      (V := fun u : Metric.sphere (0 : Point d) 1 => capV ϱ χ d t (u : Point d)) hR ν₀ u
  have hπP : ∀ u : Point d, IsProbabilityMeasure (capPi ϱ χ d t u) :=
    fun u => capPi_isProbabilityMeasure hχ u hcont hh
  have hI1 : Integrable (fun u : Metric.sphere (0 : Point d) 1 =>
      (capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d))) (sphereUnif d) := by
    refine Integrable.of_bound hπm.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun u => ?_)
    have := hπP (u : Point d)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hI2 : Integrable (fun u : Metric.sphere (0 : Point d) 1 =>
      (outputLaw A (capV ϱ χ d t (u : Point d)) ν₀).real (capSet d t (u : Point d)))
      (sphereUnif d) := by
    refine Integrable.of_bound hρm.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun u => ?_)
    have := hρP u
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  constructor
  · have h2 : ∫ u, (outputLaw A (capV ϱ χ d t (u : Point d)) ν₀).real (capSet d t (u : Point d))
        ∂sphereUnif d ≤ c := by
      have e : ∫ u, (outputLaw A (capV ϱ χ d t (u : Point d)) ν₀).real
            (capSet d t (u : Point d)) ∂sphereUnif d =
          (∫⁻ u, outputLaw A (capV ϱ χ d t (u : Point d)) ν₀ (capSet d t (u : Point d))
            ∂sphereUnif d).toReal :=
        integral_toReal hρm.aemeasurable (ae_of_all _ fun u => by
          have := hρP u
          exact measure_lt_top _ _)
      rw [e]
      exact ENNReal.toReal_le_of_le_ofReal hc h88
    have h1 : 0.55 < ∫ u, (capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d))
        ∂sphereUnif d := by
      have hgt : ∀ u : Metric.sphere (0 : Point d) 1,
          0 < (capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) - 0.55 :=
        fun u => sub_pos.mpr (h89 _ (mem_sphere_zero_iff_norm.mp u.2))
      have hpos : 0 < ∫ u, ((capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) - 0.55)
          ∂sphereUnif d := by
        rw [integral_pos_iff_support_of_nonneg (fun u => (hgt u).le)
          (hI1.sub (integrable_const _))]
        have hsupp : Function.support (fun u : Metric.sphere (0 : Point d) 1 =>
            (capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) - 0.55) = Set.univ :=
          Set.eq_univ_of_forall fun u => (hgt u).ne'
        rw [hsupp, measure_univ]
        exact one_pos
      rw [integral_sub hI1 (integrable_const _), integral_const, probReal_univ, one_smul] at hpos
      linarith
    rw [integral_sub hI1 hI2]
    linarith
  · refine le_trans (ofReal_integral_le_lintegral _ _) (lintegral_mono fun u => ?_)
    have := hρP u
    have := hπP (u : Point d)
    exact ENNReal.ofReal_le_ofReal (sub_le_tvDist _ _ (measurableSet_capSet d t (u : Point d)))

end SampQueryLB.LSISampling.CapSeparation

open SampQueryLB.LSISampling SampQueryLB.LSISampling.CapSeparation

theorem solution (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ (A : WarmAlgorithm d) (ν₀ : Measure (Point d)), IsProbabilityMeasure ν₀ → ∀ q : ℕ,
        (∀ u : Point d, ‖u‖ = 1 →
          ∀ᵐ p ∂(ν₀.prod seedLaw), A.numQueries (capV ϱ χ d t u) p.1 p.2 ≤ (q : ℕ∞)) →
        ∀ u₀ : Point d, ‖u₀‖ = 1 →
          0.55 - (1.002 * q + 1) * capTail d u₀ t <
            ∫ u, ((capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) -
              (outputLaw A (capV ϱ χ d t (u : Point d)) ν₀).real (capSet d t (u : Point d)))
              ∂sphereUnif d ∧
          ENNReal.ofReal (∫ u, ((capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) -
              (outputLaw A (capV ϱ χ d t (u : Point d)) ν₀).real (capSet d t (u : Point d)))
              ∂sphereUnif d) ≤
            ∫⁻ u, ENNReal.ofReal (tvDist (outputLaw A (capV ϱ χ d t (u : Point d)) ν₀)
              (capPi ϱ χ d t (u : Point d))) ∂sphereUnif d := by
  obtain ⟨C, -, h82⟩ := lemma_8_2 ϱ hϱ
  obtain ⟨D8, -, h88⟩ := proposition_8_8 ϱ χ hϱ hχ
  obtain ⟨D9, -, h89⟩ := proposition_8_9 ϱ χ hϱ hχ
  refine ⟨max (max D8 D9) 1, lt_max_of_lt_right one_pos,
    fun t ht d hd A ν₀ hν₀ q hq u₀ hu₀ => ?_⟩
  have ht4 : (256 : ℝ) ≤ t ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ht 4
    norm_num at h
    exact h
  have ht0 : (0 : ℝ) ≤ t ^ 4 := by positivity
  have hd8 : D8 * t ^ 4 ≤ (d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left D8 D9) (le_max_left _ _)) ht0) hd
  have hd9 : D9 * t ^ 4 ≤ (d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right D8 D9) (le_max_left _ _)) ht0) hd
  have hd1 : 1 ≤ d := by
    have h := mul_le_mul_of_nonneg_right (le_max_right (max D8 D9) 1) ht0
    have h2 : (1 : ℝ) ≤ d := by linarith
    exact_mod_cast h2
  obtain ⟨hc, -, hrange, -, -, -, -, -, -⟩ := h82 t ht
  exact main_step hχ hd1 hc.continuous hrange A ν₀
    (mul_nonneg (by positivity) measureReal_nonneg)
    (h88 t ht d hd8 A ν₀ hν₀ q hq u₀ hu₀) (fun u hu => h89 t ht d hd9 u hu)
