-- Prove2me | solution 1 for MFIrrev.Equilibrium.barrier_isControl
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:28:45.379529+00:00
-- url     : https://prove2.me/submissions/86606bb8-c4bb-4474-b5a2-31d706ea5a6d

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevBIC
open MFIrrev.Equilibrium

/-- right grid point `(k+1)/(n+1)` -/
noncomputable def kk (n k : ℕ) : ℝ≥0 := Real.toNNReal (((k : ℝ) + 1) / ((n : ℝ) + 1))

/-- grid index of `t` -/
noncomputable def fl (n : ℕ) (t : ℝ) : ℕ := ⌊((n : ℝ) + 1) * t⌋₊

lemma kk_fl_bounds (n : ℕ) (t : ℝ) :
    ((t.toNNReal : ℝ≥0) : ℝ) < kk n (fl n t) ∧
      (kk n (fl n t) : ℝ) ≤ (t.toNNReal : ℝ) + 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfl : fl n t = ⌊((n : ℝ) + 1) * (t.toNNReal : ℝ)⌋₊ := by
    unfold fl
    rcases le_or_gt 0 t with ht | ht
    · rw [Real.coe_toNNReal _ ht]
    · rw [Real.toNNReal_of_nonpos ht.le, NNReal.coe_zero, mul_zero, Nat.floor_zero]
      exact Nat.floor_of_nonpos (by nlinarith)
  set u : ℝ := (t.toNNReal : ℝ) with hu
  have hu0 : 0 ≤ u := NNReal.coe_nonneg _
  have hpos : 0 ≤ (((fl n t : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
  unfold kk
  rw [Real.coe_toNNReal _ hpos, hfl]
  have h1 := Nat.lt_floor_add_one (((n : ℝ) + 1) * u)
  have h2 := Nat.floor_le (mul_nonneg hn.le hu0)
  constructor
  · rw [lt_div_iff₀ hn]; linarith
  · rw [div_le_iff₀ hn]
    have : (u + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * u + 1 := by
      field_simp
    rw [this]; linarith

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma eps_eventually (S : Setting Ω)
    (hR : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω)
    (t : ℝ) (ω : Ω) :
    ∀ᶠ n : ℕ in atTop, S.ε (kk n (fl n t)) ω = S.ε t.toNNReal ω := by
  obtain ⟨h, hh, hc⟩ := hR ω t.toNNReal
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < h from hh)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨b1, b2⟩ := kk_fl_bounds n t
  apply hc
  · exact le_of_lt (by exact_mod_cast b1)
  · have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have : (kk n (fl n t) : ℝ) < (t.toNNReal : ℝ) + (h : ℝ) := by linarith
    exact_mod_cast this

lemma epsG_meas (S : Setting Ω) (hA : ∀ t, Measurable[S.ℱ t] (S.ε t))
    (hR : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω)
    (g : Fin 2 → ℝ) : Measurable (fun p : ℝ × Ω => g (S.ε p.1.toNNReal p.2)) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω => g (S.ε (kk n (fl n p.1)) p.2)) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2)) := by
      refine measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2)) (fun k => ?_)
      have hk : Measurable (S.ε (kk n k)) := (hA (kk n k)).mono (S.ℱ.le (kk n k)) le_rfl
      exact (measurable_of_countable g).comp hk
    have h2 : Measurable (fun p : ℝ × Ω => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2))
      (f := fun p : ℝ × Ω => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  apply tendsto_const_nhds.congr'
  filter_upwards [eps_eventually S hR p.1 p.2] with n hn
  simp [hn]

lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x

lemma M_meas (m : Params) (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) (t : ℝ≥0) :
    Measurable (S.M t) := by
  obtain ⟨hP, hcomp, hB, hchain, -, -, -, hito, -, -⟩ := hS
  have := hcomp
  obtain ⟨a, ha, -, -, hJ⟩ := hito.2 t
  have : AEMeasurable (S.M t) P := by
    refine hJ.aemeasurable (fun n => ?_)
    unfold EthierKurtz.itoStepSum
    refine Finset.aemeasurable_fun_sum _ (fun k hk => ?_)
    have hk' : k < 2 ^ n := Finset.mem_range.1 hk
    exact ((ha n k hk').mono (S.ℱ.le _) le_rfl).aemeasurable.mul
      ((hB.toIsPreBrownianReal.aemeasurable _).sub (hB.toIsPreBrownianReal.aemeasurable _))
  exact aemeasurable_iff_measurable.1 this


section Part2
variable (m : Params) (P : Measure Ω) (S : Setting Ω)

/-- bundled regularity facts extracted from `IsSetting` -/
structure Reg : Prop where
  adapt : ∀ t, Measurable[S.ℱ t] (S.ε t)
  rc : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω
  Mmeas : ∀ t, Measurable (S.M t)
  Mcont : ∀ ω, Continuous fun t => S.M t ω

lemma reg_of (hS : IsSetting m P S) : Reg S :=
  ⟨hS.2.2.2.1.1, hS.2.2.2.1.2.1, M_meas m P S hS, hS.2.2.2.2.2.2.2.2.1⟩

variable {S}

lemma epsG_path (hR : Reg S) (g : Fin 2 → ℝ) (ω : Ω) :
    Measurable (fun t : ℝ => g (S.ε t.toNNReal ω)) :=
  (epsG_meas S hR.adapt hR.rc g).comp (measurable_id.prodMk measurable_const)

lemma epsG_bdd (g : Fin 2 → ℝ) (j : Fin 2) : |g j| ≤ |g 0| + |g 1| := by
  fin_cases j <;> simp [abs_nonneg]

lemma sigSq_ii (hR : Reg S) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => m.σ (S.ε s.toNNReal ω) ^ 2) volume a b :=
  intervalIntegrable_of_bdd (epsG_path hR (fun j => m.σ j ^ 2) ω) _
    (fun x => epsG_bdd (fun j => m.σ j ^ 2) _) a b

lemma sigSqInt_cont (hR : Reg S) (ω : Ω) : Continuous fun t : ℝ≥0 => sigSqInt m S t ω := by
  unfold sigSqInt
  exact (intervalIntegral.continuous_primitive (sigSq_ii m hR ω) 0).comp NNReal.continuous_coe

lemma sigSqInt_meas (hR : Reg S) (t : ℝ≥0) : Measurable fun ω => sigSqInt m S t ω := by
  unfold sigSqInt
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  have hsm : StronglyMeasurable (Function.uncurry fun (ω : Ω) (s : ℝ) => m.σ (S.ε s.toNNReal ω) ^ 2) :=
    ((epsG_meas S hR.adapt hR.rc (fun j => m.σ j ^ 2)).comp measurable_swap).stronglyMeasurable
  exact (hsm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) t))).measurable


end Part2

lemma kk_tendsto (t : ℝ) :
    Tendsto (fun n => kk n (fl n t)) atTop (𝓝[≥] t.toNNReal) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n => le_of_lt (by exact_mod_cast (kk_fl_bounds n t).1)⟩
  rw [← NNReal.tendsto_coe]
  have h0 : Tendsto (fun n : ℕ => (t.toNNReal : ℝ) + 1 / ((n : ℝ) + 1)) atTop
      (𝓝 ((t.toNNReal : ℝ) + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun n => le_of_lt (kk_fl_bounds n t).1) (fun n => (kk_fl_bounds n t).2)

/-- A right-continuous process with measurable sections is jointly measurable. -/
lemma ctrl_meas (K : ℝ≥0 → Ω → ℝ) (hK : ∀ t, Measurable (K t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => K s ω) (Ici t) t) :
    Measurable (fun p : ℝ × Ω => K p.1.toNNReal p.2) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω => K (kk n (fl n p.1)) p.2) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω => K (kk n q.1) q.2) :=
      measurable_from_prod_countable_right (f := fun q : ℕ × Ω => K (kk n q.1) q.2)
        (fun k => hK (kk n k))
    have h2 : Measurable (fun p : ℝ × Ω => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω => K (kk n q.1) q.2)
      (f := fun p : ℝ × Ω => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  exact (hrc p.2 p.1.toNNReal).tendsto.comp (kk_tendsto p.1)

section Main
variable (m : Params) {S : Setting Ω}

lemma Y_cont (hR : Reg S) (x : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => Y m S x t ω := by
  unfold Y
  have := sigSqInt_cont m hR ω
  have := hR.Mcont ω
  fun_prop

lemma Y_meas (hR : Reg S) (x : ℝ) : Measurable fun p : ℝ≥0 × Ω => Y m S x p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => Y m S x t ω)
    (Y_cont m hR x) (fun t => by
      unfold Y
      have := sigSqInt_meas m hR t
      have := hR.Mmeas t
      fun_prop)

lemma Y_pos (x : ℝ) (hx : 0 < x) (t : ℝ≥0) (ω : Ω) : 0 < Y m S x t ω := by
  unfold Y; positivity

lemma X_eq (x : ℝ) (I : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    X m S x I t ω = Y m S x t ω * Real.exp (I t ω) := by
  unfold X Y; rw [mul_assoc, ← Real.exp_add]

end Main

section Growth
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma pcond_prob (hS : IsSetting m P S) (i : Fin 2) : IsProbabilityMeasure (Pcond P S i) := by
  haveI := hS.1
  exact cond_isProbabilityMeasure (hS.2.2.2.2.1 i).ne'

lemma Xbar_cont (hR : Reg S) (x : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => Xbar m S x t ω := by
  unfold Xbar
  have := sigSqInt_cont m hR ω
  have := hR.Mcont ω
  fun_prop

lemma Xbar_meas (hR : Reg S) (x : ℝ) : Measurable fun p : ℝ≥0 × Ω => Xbar m S x p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => Xbar m S x t ω)
    (Xbar_cont m hR x) (fun t => by
      unfold Xbar
      have := sigSqInt_meas m hR t
      have := hR.Mmeas t
      fun_prop)

noncomputable def smax : ℝ := max (m.σ 0 ^ 2) (m.σ 1 ^ 2)

lemma sig_le (j : Fin 2) : m.σ j ^ 2 ≤ smax m := by
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma sigSqInt_le (hR : Reg S) (t : ℝ≥0) (ω : Ω) : sigSqInt m S t ω ≤ smax m * t := by
  unfold sigSqInt
  have h := intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) (sigSq_ii m hR ω 0 t)
    (intervalIntegrable_const (c := smax m)) (fun s _ => sig_le m _)
  simpa [mul_comm] using h

lemma Xbar_split (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    Xbar m S x t ω = x * Real.exp (S.M t ω - sigSqInt m S t ω / 2)
      * Real.exp (-(m.δ * t) + sigSqInt m S t ω) := by
  unfold Xbar
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring


end Growth
/-- The regime path stopped at a deterministic time `u` is jointly measurable. -/
lemma epsStop_meas {Ω' : Type} [m0 : MeasurableSpace Ω'] (ε : ℝ≥0 → Ω' → Fin 2) (u : ℝ≥0)
    (hA : ∀ t, t ≤ u → Measurable (ε t))
    (hrc : ∀ (ω : Ω') (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → ε s ω = ε t ω)
    (g : Fin 2 → ℝ) : Measurable (fun p : ℝ × Ω' => g (ε (min p.1.toNNReal u) p.2)) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω' => g (ε (min (kk n (fl n p.1)) u) p.2)) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω' => g (ε (min (kk n q.1) u) q.2)) := by
      refine measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω' => g (ε (min (kk n q.1) u) q.2)) (fun k => ?_)
      show Measurable fun y => g (ε (min (kk n k) u) y)
      exact (measurable_of_countable g).comp (hA _ (min_le_right _ _))
    have h2 : Measurable (fun p : ℝ × Ω' => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω' => g (ε (min (kk n q.1) u) q.2))
      (f := fun p : ℝ × Ω' => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  apply tendsto_const_nhds.congr'
  rcases lt_or_ge p.1.toNNReal u with hlt | hge
  · obtain ⟨h, hh, hc⟩ := hrc p.2 p.1.toNNReal
    have hev1 : ∀ᶠ n : ℕ in atTop, kk n (fl n p.1) < u :=
      ((kk_tendsto p.1).mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hlt)
    have hev2 : ∀ᶠ n : ℕ in atTop, kk n (fl n p.1) < p.1.toNNReal + h :=
      ((kk_tendsto p.1).mono_right nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (lt_add_of_pos_right _ hh))
    filter_upwards [hev1, hev2] with n hn1 hn2
    show g (ε (min p.1.toNNReal u) p.2) = g (ε (min (kk n (fl n p.1)) u) p.2)
    rw [min_eq_left hn1.le, min_eq_left hlt.le,
      hc (kk n (fl n p.1)) (le_of_lt (by exact_mod_cast (kk_fl_bounds n p.1).1)) hn2]
  · refine Eventually.of_forall fun n => ?_
    have : u ≤ kk n (fl n p.1) :=
      hge.trans (le_of_lt (by exact_mod_cast (kk_fl_bounds n p.1).1))
    show g (ε (min p.1.toNNReal u) p.2) = g (ε (min (kk n (fl n p.1)) u) p.2)
    rw [min_eq_right this, min_eq_right hge]

/-- `ω ↦ ∫₀ᵘ g(ε_s ω) ds` is measurable for any σ-algebra making `ε_t`, `t ≤ u`, measurable. -/
lemma intStop_meas {Ω' : Type} [m0 : MeasurableSpace Ω'] (ε : ℝ≥0 → Ω' → Fin 2) (u : ℝ≥0)
    (hA : ∀ t, t ≤ u → Measurable (ε t))
    (hrc : ∀ (ω : Ω') (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → ε s ω = ε t ω)
    (g : Fin 2 → ℝ) :
    Measurable (fun ω => ∫ s in (0 : ℝ)..(u : ℝ), g (ε s.toNNReal ω)) := by
  have he : (fun ω => ∫ s in (0 : ℝ)..(u : ℝ), g (ε s.toNNReal ω)) =
      fun ω => ∫ s in Ioc (0 : ℝ) u, g (ε (min s.toNNReal u) ω) := by
    funext ω
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg u)]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    have : s.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 hs.2
    simp only [min_eq_left this]
  rw [he]
  have hsm : StronglyMeasurable
      (Function.uncurry fun (ω : Ω') (s : ℝ) => g (ε (min s.toNNReal u) ω)) :=
    ((epsStop_meas ε u hA hrc g).comp measurable_swap).stronglyMeasurable
  exact (hsm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) u))).measurable

section Iem

/-- a function a.e. equal to an `F`-measurable one is `F`-measurable when `F` contains the null
sets -/
lemma aug_meas {P : Measure Ω} {F : MeasurableSpace Ω}
    (hnull : ∀ N, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[F] N)
    {f g : Ω → ℝ} (hf : Measurable[mΩ] f) (hg : Measurable[F] g) (hgm : Measurable[mΩ] g)
    (hfg : f =ᵐ[P] g) : Measurable[F] f := by
  intro B hB
  set D := {ω | f ω ≠ g ω} with hD
  have hDm : MeasurableSet[mΩ] D := by
    have := (measurableSet_eq_fun hf hgm).compl
    exact this
  have hD0 : P D = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hfg; exact hfg
  have hDF : MeasurableSet[F] D := hnull D hDm hD0
  have e : f ⁻¹' B = (g ⁻¹' B \ D) ∪ (f ⁻¹' B ∩ D) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_diff, mem_inter_iff, hD, mem_setOf_eq, not_not]
    constructor
    · intro h
      by_cases hω : f ω = g ω
      · left; exact ⟨hω ▸ h, hω⟩
      · right; exact ⟨h, hω⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
      · rw [h2]; exact h1
      · exact h1
  rw [e]
  exact ((hg hB).diff hDF).union
    (hnull _ ((hf hB).inter hDm) (measure_mono_null inter_subset_right hD0))

lemma meas_of_tendsto_ae {Ω' : Type} [m0 : MeasurableSpace Ω'] (μ : Measure Ω')
    {f : ℕ → Ω' → ℝ} {g : Ω' → ℝ} (hf : ∀ n, Measurable (f n))
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    ∃ g' : Ω' → ℝ, Measurable g' ∧ g =ᵐ[μ] g' := by
  have hae := aemeasurable_of_tendsto_metrizable_ae' (fun n => (hf n).aemeasurable) h
  exact ⟨hae.mk g, hae.measurable_mk, hae.ae_eq_mk⟩

/-- integrability from a second-moment bound -/
lemma int_of_sq {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (h : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ ≤ B) : Integrable f μ := by
  refine ⟨hf, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ ω, ‖f ω‖ₑ ∂μ ≤ ∫⁻ ω, (1 + ENNReal.ofReal (f ω ^ 2)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (f ω), sq_abs (f ω)]
    _ = μ univ + ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, lt_of_le_of_lt h hB.lt_top⟩

/-- Fatou for second moments -/
lemma sq_fatou {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, Measurable (f n))
    {B : ℝ≥0∞} (hb : ∀ n, ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂μ ≤ B)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂μ ≤ B := by
  calc ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂μ
      = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (f n ω ^ 2)) atTop ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with ω hω
        have : Tendsto (fun n => ENNReal.ofReal (f n ω ^ 2)) atTop
            (𝓝 (ENNReal.ofReal (g ω ^ 2))) := ENNReal.tendsto_ofReal (hω.pow 2)
        exact this.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂μ) atTop :=
        lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp ((hf n).pow_const 2))
    _ ≤ liminf (fun _ : ℕ => B) atTop := liminf_le_liminf (Eventually.of_forall hb)
    _ = B := liminf_const B

/-- `L¹` convergence from a.e. convergence and a uniform second-moment bound -/
lemma L1_conv {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hb : ∀ n, ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂μ ≤ B)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  have hgi : Integrable g μ := int_of_sq hg.aestronglyMeasurable hB (sq_fatou hf hb hlim)
  have hfi : ∀ n, Integrable (f n) μ := fun n => int_of_sq (hf n).aestronglyMeasurable hB (hb n)
  have hui : UnifIntegrable f 1 μ := by
    refine unifIntegrable_of' le_rfl ENNReal.one_ne_top (fun n => (hf n).stronglyMeasurable) ?_
    intro ε hε
    set b := B.toReal with hb_def
    have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
    set C : ℝ≥0 := Real.toNNReal (b / ε + 1) with hC
    have hCr : (C : ℝ) = b / ε + 1 := Real.coe_toNNReal _ (by positivity)
    have hC0 : (0 : ℝ) < C := by rw [hCr]; positivity
    refine ⟨C, by exact_mod_cast hC0, fun n => ?_⟩
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc ∫⁻ x, ‖{x | C ≤ ‖f n x‖₊}.indicator (f n) x‖ₑ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (1 / C) * ENNReal.ofReal (f n x ^ 2) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [Set.indicator_apply]
          split_ifs with h
          · rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm_eq_enorm]
            apply ENNReal.ofReal_le_ofReal
            have h' : (C : ℝ) ≤ |f n x| := by
              have := NNReal.coe_le_coe.2 h
              simpa [Real.norm_eq_abs] using this
            rw [Real.norm_eq_abs, ← sq_abs, div_mul_eq_mul_div, one_mul, le_div_iff₀ hC0]
            nlinarith [abs_nonneg (f n x)]
          · simp
      _ = ENNReal.ofReal (1 / C) * ∫⁻ x, ENNReal.ofReal (f n x ^ 2) ∂μ :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp ((hf n).pow_const 2))
      _ ≤ ENNReal.ofReal (1 / C) * B := by gcongr; exact hb n
      _ = ENNReal.ofReal (b / C) := by
          rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul (by positivity), ← hb_def]
          ring_nf
      _ ≤ ENNReal.ofReal ε := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ hC0, hCr, mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
          linarith
  have hL := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hf n).aestronglyMeasurable) (memLp_one_iff_integrable.2 hgi) hui hlim
  refine tendsto_integral_of_L1 g hg.aestronglyMeasurable (Eventually.of_forall hfi) ?_
  simpa [eLpNorm_one_eq_lintegral_enorm] using hL

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma B_adapted (hS : IsSetting m P S) (r : ℝ≥0) : Measurable[S.ℱ r] (S.B r) := by
  refine Measurable.of_comap_le ?_
  rw [hS.2.2.2.2.2.2.1 r]
  exact le_sup_of_le_left (le_iSup₂_of_le (f := fun s (_ : s ≤ r) =>
    MeasurableSpace.comap (S.B s) inferInstance ⊔ MeasurableSpace.comap (S.ε s) inferInstance)
    r le_rfl le_sup_left)

lemma null_in (hS : IsSetting m P S) (t : ℝ≥0) :
    ∀ N, MeasurableSet N → P N = 0 → MeasurableSet[S.ℱ t] N := by
  intro N hN h0
  rw [hS.2.2.2.2.2.2.1 t]
  exact (le_sup_right : MeasurableSpace.generateFrom {A | MeasurableSet A ∧ P A = 0} ≤ _) N
    (MeasurableSpace.measurableSet_generateFrom ⟨hN, h0⟩)

lemma grid_le (t : ℝ≥0) (n k : ℕ) (hk : k ≤ 2 ^ n) : (k : ℝ≥0) * t / (2 : ℝ≥0) ^ n ≤ t := by
  rw [div_le_iff₀ (by positivity)]
  calc (k : ℝ≥0) * t ≤ (2 : ℝ≥0) ^ n * t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (zero_le : (0 : ℝ≥0) ≤ t)
    _ = t * 2 ^ n := mul_comm _ _

/-- `M_t` is `𝓕_t`-measurable. -/
lemma M_adapted (hS : IsSetting m P S) (t : ℝ≥0) : Measurable[S.ℱ t] (S.M t) := by
  haveI := hS.1
  obtain ⟨a, ha, -, -, hJ⟩ := hS.2.2.2.2.2.2.2.1.2 t
  have hSm : ∀ n, Measurable[S.ℱ t] (EthierKurtz.itoStepSum S.B t n (a n)) := by
    intro n
    unfold EthierKurtz.itoStepSum
    refine Finset.measurable_sum _ fun k hk => ?_
    have hk' : k < 2 ^ n := Finset.mem_range.1 hk
    have hle1 := grid_le t n k hk'.le
    have hle2 : ((k : ℝ≥0) + 1) * t / (2 : ℝ≥0) ^ n ≤ t := by
      have := grid_le t n (k + 1) hk'
      push_cast at this; exact this
    exact ((ha n k hk').mono (S.ℱ.mono hle1) le_rfl).mul
      (((B_adapted m hS _).mono (S.ℱ.mono hle2) le_rfl).sub
        ((B_adapted m hS _).mono (S.ℱ.mono hle1) le_rfl))
  obtain ⟨ns, -, hns⟩ := hJ.exists_seq_tendsto_ae
  have hle := S.ℱ.le t
  have hMm := M_meas m P S hS t
  -- the a.e. convergence also holds for the trimmed measure
  have htr : ∀ᵐ ω ∂(P.trim hle), Tendsto
      (fun i => EthierKurtz.itoStepSum S.B t (ns i) (a (ns i)) ω) atTop (𝓝 (S.M t ω)) := by
    rw [ae_iff] at hns ⊢
    obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null hns
    have hNF := null_in m hS t N hNm hN0
    exact measure_mono_null hsub (by rw [trim_measurableSet_eq hle hNF]; exact hN0)
  obtain ⟨g, hgm, hg⟩ := @meas_of_tendsto_ae Ω (S.ℱ t) (P.trim hle) _ _
    (fun i => hSm (ns i)) htr
  have heq : S.M t =ᵐ[P] g := ae_eq_of_ae_eq_trim hg
  exact aug_meas (null_in m hS t) hMm hgm (hgm.mono hle le_rfl) heq

end Iem

section Barrier
variable (m : Params) {S : Setting Ω}

/-- the function whose running supremum defines the barrier control -/
noncomputable def gB (S : Setting Ω) (a : Fin 2 → ℝ) (x : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  Real.log (a (S.ε s ω) / x) + (m.δ * (s : ℝ) + sigSqInt m S s ω / 2) - S.M s ω

lemma barrier_eq (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    barrier m S a x t ω = max 0 (⨆ s : Icc (0 : ℝ≥0) t, gB m S a x s ω) := rfl

lemma gB_cont_part (hR : Reg S) (ω : Ω) :
    Continuous fun s : ℝ≥0 => m.δ * (s : ℝ) + sigSqInt m S s ω / 2 - S.M s ω := by
  have := sigSqInt_cont m hR ω
  have := hR.Mcont ω
  fun_prop

lemma gB_le (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (t : ℝ≥0) :
    ∃ C, ∀ s : ℝ≥0, s ≤ t → gB m S a x s ω ≤ C := by
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).bddAbove_image
    (gB_cont_part m hR ω).continuousOn
  refine ⟨max (Real.log (a 0 / x)) (Real.log (a 1 / x)) + C1, fun s hs => ?_⟩
  have h1 : Real.log (a (S.ε s ω) / x) ≤ max (Real.log (a 0 / x)) (Real.log (a 1 / x)) := by
    rcases Fin.exists_fin_two.mp ⟨S.ε s ω, rfl⟩ with h | h <;> rw [h]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h2 := hC1 ⟨s, ⟨zero_le, hs⟩, rfl⟩
  unfold gB
  linarith

lemma gB_bdd (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (t : ℝ≥0) :
    BddAbove (Set.range fun s : Icc (0 : ℝ≥0) t => gB m S a x s ω) := by
  obtain ⟨C, hC⟩ := gB_le m hR a x ω t
  exact ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s s.2.2⟩

lemma gB_rc (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (s : ℝ≥0) :
    ContinuousWithinAt (fun u => gB m S a x u ω) (Ici s) s := by
  obtain ⟨h, hh, hc⟩ := hR.rc ω s
  have hev : (fun u => Real.log (a (S.ε u ω) / x)) =ᶠ[𝓝[≥] s]
      fun _ => Real.log (a (S.ε s ω) / x) := by
    filter_upwards [Ico_mem_nhdsGE (show s < s + h by exact lt_add_of_pos_right s hh)] with u hu
    rw [hc u hu.1 hu.2]
  have h1 : ContinuousWithinAt (fun u => Real.log (a (S.ε u ω) / x)) (Ici s) s :=
    continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  have h2 := (gB_cont_part m hR ω).continuousWithinAt (s := Ici s) (x := s)
  have := h1.add h2
  refine this.congr (fun u _ => ?_) ?_ <;> (simp only [Pi.add_apply]; unfold gB; ring)

lemma gB_meas (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (s : ℝ≥0) :
    Measurable fun ω => gB m S a x s ω := by
  unfold gB
  have he : Measurable (S.ε s) := (hR.adapt s).mono (S.ℱ.le s) le_rfl
  have h1 : Measurable fun ω => Real.log (a (S.ε s ω) / x) :=
    (measurable_of_countable (fun j : Fin 2 => Real.log (a j / x))).comp he
  have h2 := sigSqInt_meas m hR s
  have h3 := hR.Mmeas s
  fun_prop

/-- countable index set: rational times before `t`, and `t` itself -/
noncomputable def ptB (t : ℝ≥0) : Option {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < t} → ℝ≥0
  | none => t
  | some q => (q.1 : ℝ).toNNReal

lemma ptB_le (t : ℝ≥0) (i : Option {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < t}) : ptB t i ≤ t := by
  cases i with
  | none => exact le_rfl
  | some q => exact Real.toNNReal_le_iff_le_coe.2 q.2.2.le

lemma sup_eq (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    (⨆ s : Icc (0 : ℝ≥0) t, gB m S a x s ω) =
      ⨆ i : Option {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < t}, gB m S a x (ptB t i) ω := by
  have hb := gB_bdd m hR a x ω t
  obtain ⟨C, hC⟩ := gB_le m hR a x ω t
  have hb' : BddAbove (Set.range fun i : Option {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < t} =>
      gB m S a x (ptB t i) ω) := ⟨C, by rintro _ ⟨i, rfl⟩; exact hC _ (ptB_le t i)⟩
  haveI : Nonempty (Icc (0 : ℝ≥0) t) := ⟨⟨0, le_rfl, zero_le⟩⟩
  apply le_antisymm
  · apply ciSup_le
    rintro ⟨s, hs0, hst⟩
    rcases eq_or_lt_of_le hst with h | h
    · subst h
      exact le_ciSup hb' none
    · -- approximate `s` from the right by rationals below `t`
      have hseq : ∀ n : ℕ, ∃ q : ℚ, (s : ℝ) < q ∧ (q : ℝ) < t ∧
          (q : ℝ) < (s : ℝ) + 1 / ((n : ℝ) + 1) := by
        intro n
        have hlt : (s : ℝ) < min (t : ℝ) ((s : ℝ) + 1 / ((n : ℝ) + 1)) := by
          apply lt_min (by exact_mod_cast h)
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
        exact ⟨r, hr1, lt_of_lt_of_le hr2 (min_le_left _ _), lt_of_lt_of_le hr2 (min_le_right _ _)⟩
      choose q hq1 hq2 hq3 using hseq
      have hq0 : ∀ n, (0 : ℝ) ≤ q n := fun n => le_trans (NNReal.coe_nonneg s) (hq1 n).le
      have hcoe : ∀ n, (((q n : ℝ).toNNReal : ℝ≥0) : ℝ) = q n := fun n => Real.coe_toNNReal _ (hq0 n)
      have htend : Tendsto (fun n => ((q n : ℝ).toNNReal)) atTop (𝓝[≥] s) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => ?_⟩
        · rw [← NNReal.tendsto_coe]
          have h0 : Tendsto (fun n : ℕ => (s : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((s : ℝ) + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          rw [add_zero] at h0
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
            (fun n => ?_) (fun n => ?_)
          · show (s : ℝ) ≤ (((q n : ℝ).toNNReal : ℝ≥0) : ℝ)
            rw [hcoe]; exact (hq1 n).le
          · show (((q n : ℝ).toNNReal : ℝ≥0) : ℝ) ≤ _
            rw [hcoe]; exact (hq3 n).le
        · show s ≤ (q n : ℝ).toNNReal
          rw [← NNReal.coe_le_coe, hcoe]; exact (hq1 n).le
      have hlim := (gB_rc m hR a x ω s).tendsto.comp htend
      exact le_of_tendsto' hlim fun n => le_ciSup hb' (some ⟨q n, hq0 n, hq2 n⟩)
  · apply ciSup_le
    intro i
    exact le_ciSup hb ⟨ptB t i, zero_le, ptB_le t i⟩

lemma barrier_meas (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) :
    Measurable (barrier m S a x t) := by
  have : barrier m S a x t = fun ω =>
      max 0 (⨆ i : Option {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < t}, gB m S a x (ptB t i) ω) := by
    funext ω; rw [barrier_eq, sup_eq m hR]
  rw [this]
  exact measurable_const.max (Measurable.iSup fun i => gB_meas m hR a x _)

lemma Xb_meas (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) :
    Measurable fun ω => X m S x (barrier m S a x) t ω := by
  unfold X
  have h1 := sigSqInt_meas m hR t
  have h2 := hR.Mmeas t
  have h3 := barrier_meas m hR a x t
  fun_prop

lemma barrier_mono (hR : Reg S) (a a' : Fin 2 → ℝ) (x : ℝ) (hx : 0 < x) (ha : ∀ j, 0 < a j)
    (haa' : ∀ j, a j ≤ a' j) (t : ℝ≥0) (ω : Ω) :
    barrier m S a x t ω ≤ barrier m S a' x t ω := by
  rw [barrier_eq, barrier_eq]
  refine max_le_max le_rfl (ciSup_mono (gB_bdd m hR a' x ω t) fun s => ?_)
  unfold gB
  have : Real.log (a (S.ε s ω) / x) ≤ Real.log (a' (S.ε s ω) / x) :=
    Real.log_le_log (div_pos (ha _) hx) (div_le_div_of_nonneg_right (haa' _) hx.le)
  linarith

lemma Xb_mono (hR : Reg S) (a a' : Fin 2 → ℝ) (x : ℝ) (hx : 0 < x) (ha : ∀ j, 0 < a j)
    (haa' : ∀ j, a j ≤ a' j) (t : ℝ≥0) (ω : Ω) :
    X m S x (barrier m S a x) t ω ≤ X m S x (barrier m S a' x) t ω := by
  unfold X
  have := barrier_mono m hR a a' x hx ha haa' t ω
  gcongr

lemma Xb_ge (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (hx : 0 < x) (ha : ∀ j, 0 < a j)
    (t : ℝ≥0) (ω : Ω) : a (S.ε t ω) ≤ X m S x (barrier m S a x) t ω := by
  have hge : gB m S a x t ω ≤ barrier m S a x t ω := by
    rw [barrier_eq]
    exact le_max_of_le_right (le_ciSup (gB_bdd m hR a x ω t) ⟨t, zero_le, le_rfl⟩)
  unfold gB at hge
  unfold X
  have hpos : 0 < a (S.ε t ω) / x := div_pos (ha _) hx
  calc a (S.ε t ω) = x * Real.exp (Real.log (a (S.ε t ω) / x)) := by
        rw [Real.exp_log hpos]; field_simp
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hx.le
        apply Real.exp_le_exp.2
        linarith

end Barrier

section BIC
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma sig_adapted (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) (s : ℝ≥0) :
    Measurable[S.ℱ s] fun ω => sigSqInt m S s ω := by
  have hR := reg_of m P S hS
  exact @intStop_meas Ω (S.ℱ s) S.ε s (fun r hr => (hR.adapt r).mono (S.ℱ.mono hr) le_rfl) hR.rc
    (fun i => m.σ i ^ 2)

lemma gB_adapted (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (x : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[S.ℱ t] fun ω => gB m S a x s ω := by
  have hR := reg_of m P S hS
  unfold gB
  have he : Measurable[S.ℱ t] (S.ε s) := (hR.adapt s).mono (S.ℱ.mono hst) le_rfl
  have h1 : Measurable[S.ℱ t] fun ω => Real.log (a (S.ε s ω) / x) :=
    (measurable_of_countable (fun j : Fin 2 => Real.log (a j / x))).comp he
  have h2 : Measurable[S.ℱ t] fun ω => sigSqInt m S s ω :=
    (sig_adapted m hS s).mono (S.ℱ.mono hst) le_rfl
  have h3 : Measurable[S.ℱ t] (S.M s) := (M_adapted m hS s).mono (S.ℱ.mono hst) le_rfl
  exact (h1.add (measurable_const.add (h2.div_const 2))).sub h3

lemma sup_mono' (m : Params) {S : Setting Ω} (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (⨆ u : Icc (0 : ℝ≥0) s, gB m S a x u ω) ≤ ⨆ u : Icc (0 : ℝ≥0) t, gB m S a x u ω := by
  haveI : Nonempty (Icc (0 : ℝ≥0) s) := ⟨⟨0, le_rfl, zero_le⟩⟩
  apply ciSup_le
  rintro ⟨u, hu0, hus⟩
  exact le_ciSup (gB_bdd m hR a x ω t) ⟨u, hu0, hus.trans hst⟩

lemma sup_rc (m : Params) {S : Setting Ω} (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω)
    (t0 : ℝ≥0) :
    ContinuousWithinAt (fun t => ⨆ s : Icc (0 : ℝ≥0) t, gB m S a x s ω) (Ici t0) t0 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hg⟩ := Metric.continuousWithinAt_iff.1 (gB_rc m hR a x ω t0) (ε / 2)
    (half_pos hε)
  refine ⟨δ, hδ, fun {u} hu hdu => ?_⟩
  have hu' : t0 ≤ u := hu
  have hmono := sup_mono' m hR a x ω hu'
  have hgt0 := le_ciSup (gB_bdd m hR a x ω t0) ⟨t0, zero_le, le_rfl⟩
  have hup : (⨆ s : Icc (0 : ℝ≥0) u, gB m S a x s ω) ≤
      (⨆ s : Icc (0 : ℝ≥0) t0, gB m S a x s ω) + ε / 2 := by
    haveI : Nonempty (Icc (0 : ℝ≥0) u) := ⟨⟨0, le_rfl, zero_le⟩⟩
    apply ciSup_le
    rintro ⟨s, hs0, hsu⟩
    rcases le_total s t0 with h | h
    · have := le_ciSup (gB_bdd m hR a x ω t0) ⟨s, hs0, h⟩
      have : (0 : ℝ) < ε / 2 := half_pos hε
      simp only at *
      linarith
    · have hds : dist s t0 < δ := by
        rw [NNReal.dist_eq] at hdu ⊢
        have h1 : ((t0 : ℝ)) ≤ s := by exact_mod_cast h
        have h2 : (s : ℝ) ≤ u := by exact_mod_cast hsu
        rw [abs_of_nonneg (by linarith)] at ⊢
        rw [abs_of_nonneg (by linarith)] at hdu
        linarith
      have := hg (show s ∈ Ici t0 from h) hds
      rw [Real.dist_eq, abs_lt] at this
      simp only at *
      linarith [this.2]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [half_pos hε]

theorem bic_main (m : Params) (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (x : ℝ) : IsControl S (barrier m S a x) := by
  have hR := reg_of m P S hS
  refine ⟨fun t => ?_, fun t ω => le_max_left _ _, fun ω s t hst => ?_, fun ω t => ?_⟩
  · have : barrier m S a x t = fun ω =>
        max 0 (⨆ i : Option {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < t}, gB m S a x (ptB t i) ω) := by
      funext ω; rw [barrier_eq, sup_eq m hR]
    rw [this]
    exact measurable_const.max (Measurable.iSup fun i => gB_adapted m hS a x (ptB_le t i))
  · show barrier m S a x s ω ≤ barrier m S a x t ω
    rw [barrier_eq, barrier_eq]
    exact max_le_max le_rfl (sup_mono' m hR a x ω hst)
  · exact continuousWithinAt_const.max (sup_rc m hR a x ω t)

end BIC
end MFIrrevBIC

open MFIrrev.Equilibrium in
theorem solution (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (x : ℝ) :
    IsControl S (barrier m S a x) :=
  MFIrrevBIC.bic_main m P S hS a x
