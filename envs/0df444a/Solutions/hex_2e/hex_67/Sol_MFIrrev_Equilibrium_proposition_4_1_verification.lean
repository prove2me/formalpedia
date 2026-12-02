-- Prove2me | solution 1 for MFIrrev.Equilibrium.proposition_4_1_verification
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:35:36.986167+00:00
-- url     : https://prove2.me/submissions/92e304c2-8611-43d5-a81f-6cb19d2db904
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_9b.hex_d3.Thm_MFIrrev_Equilibrium_verif_finite_le
import Theorems.hex_5f.hex_1a.Thm_MFIrrev_Equilibrium_verif_finite_eq_barrier
import Theorems.hex_7f.hex_04.Thm_MFIrrev_Equilibrium_barrier_admissible

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevVR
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

noncomputable def F (K : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ → ℝ := fun t => Real.exp (MFIrrev.Equilibrium.ext K ω t)

section Ctrl
variable {S : Setting Ω} {K : ℝ≥0 → Ω → ℝ}

lemma ext_nonneg (hK : IsControl S K) (ω : Ω) (t : ℝ) : 0 ≤ MFIrrev.Equilibrium.ext K ω t := by
  unfold MFIrrev.Equilibrium.ext; split_ifs
  · exact le_rfl
  · exact hK.2.1 _ _

lemma F_mono (hK : IsControl S K) (ω : Ω) : Monotone (F K ω) := by
  intro s t hst
  unfold F MFIrrev.Equilibrium.ext
  apply Real.exp_le_exp.2
  by_cases ht : t < 0
  · have hs : s < 0 := lt_of_le_of_lt hst ht
    simp [hs, ht]
  · by_cases hs : s < 0
    · simp only [hs, ht, if_true, if_false]; exact hK.2.1 _ _
    · simp only [hs, ht, if_false]
      exact hK.2.2.1 ω (Real.toNNReal_le_toNNReal hst)

lemma path_rc (hK : IsControl S K) (ω : Ω) (t : ℝ) :
    ContinuousWithinAt (fun s : ℝ => K s.toNNReal ω) (Ici t) t := by
  have h := hK.2.2.2 ω t.toNNReal
  exact ContinuousWithinAt.comp (g := fun s => K s ω) (f := Real.toNNReal) h
    continuous_real_toNNReal.continuousWithinAt
    (fun s hs => Real.toNNReal_le_toNNReal hs)

lemma F_rc (hK : IsControl S K) (ω : Ω) (t : ℝ) : ContinuousWithinAt (F K ω) (Ioi t) t := by
  by_cases ht : t < 0
  · refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [F, MFIrrev.Equilibrium.ext, show s < 0 from hs]
  · push Not at ht
    have h1 : ContinuousWithinAt (fun s : ℝ => Real.exp (K s.toNNReal ω)) (Ici t) t :=
      Real.continuous_exp.continuousAt.comp_continuousWithinAt (path_rc hK ω t)
    refine (h1.congr (fun s hs => ?_) ?_).mono Ioi_subset_Ici_self
    · have : ¬ s < 0 := not_lt.2 (le_trans ht hs)
      simp [F, MFIrrev.Equilibrium.ext, this]
    · have : ¬ t < 0 := not_lt.2 ht
      simp [F, MFIrrev.Equilibrium.ext, this]

lemma stieltjes_coe (hK : IsControl S K) (ω : Ω) (t : ℝ) :
    (F_mono hK ω).stieltjesFunction t = F K ω t :=
  (F_mono hK ω).continuousWithinAt_Ioi_iff_rightLim_eq.1 (F_rc hK ω t)

lemma expMeasure_eq (hK : IsControl S K) (ω : Ω) :
    MFIrrev.Equilibrium.expMeasure K ω = (F_mono hK ω).stieltjesFunction.measure := by
  unfold MFIrrev.Equilibrium.expMeasure
  exact dif_pos (F_mono hK ω)

lemma F_neg (ω : Ω) {t : ℝ} (ht : t < 0) : F K ω t = 1 := by
  simp [F, MFIrrev.Equilibrium.ext, ht]

lemma expMeasure_Iic (hK : IsControl S K) (ω : Ω) (t : ℝ) :
    MFIrrev.Equilibrium.expMeasure K ω (Iic t) = ENNReal.ofReal (F K ω t - 1) := by
  rw [expMeasure_eq hK ω, StieltjesFunction.measure_Iic _ (l := 1), stieltjes_coe hK ω t]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
  rw [stieltjes_coe hK ω s, F_neg ω hs]

end Ctrl

section VRA

lemma wcomp_meas (w : ℝ → Fin 2 → ℝ) (hw : ∀ j, ContinuousOn (fun y => w y j) (Ici 0))
    {f : Ω → ℝ} {e : Ω → Fin 2} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (he : Measurable e) :
    Measurable fun ω => w (f ω) (e ω) := by
  have h1 : Measurable (fun p : Fin 2 × ℝ => w (max p.2 0) p.1) := by
    refine measurable_from_prod_countable_right (fun j => ?_)
    exact ((hw j).comp_continuous (continuous_id.max continuous_const)
      (fun y => le_max_right y 0)).measurable
  have e1 : (fun ω => w (f ω) (e ω)) =
      (fun p : Fin 2 × ℝ => w (max p.2 0) p.1) ∘ (fun ω => (e ω, f ω)) := by
    funext ω; simp [max_eq_left (hf0 ω)]
  rw [e1]; exact h1.comp (he.prodMk hf)

lemma F_meas {K : ℝ≥0 → Ω → ℝ} (hK : ∀ t, Measurable (K t)) (t : ℝ) :
    Measurable fun ω => F K ω t := by
  unfold F MFIrrev.Equilibrium.ext
  by_cases ht : t < 0
  · simp only [ht, if_true]; exact measurable_const
  · simp only [ht, if_false]; exact (hK _).exp

lemma circT_meas {S : Setting Ω} {K : ℝ≥0 → Ω → ℝ} (hK : IsControl S K)
    (f : Ω × ℝ → ℝ≥0∞) (hf : Measurable f) (T : ℝ) :
    Measurable fun ω => ∫⁻ t in Icc (0 : ℝ) T, f (ω, t) ∂(MFIrrev.Equilibrium.expMeasure K ω) := by
  have hKm : ∀ t, Measurable (K t) := fun t => (hK.1 t).mono (S.ℱ.le t) le_rfl
  have hms_eq : ∀ ω, MFIrrev.Equilibrium.expMeasure K ω (Iic T) = ENNReal.ofReal (F K ω T - 1) :=
    fun ω => expMeasure_Iic hK ω T
  have hms_fin : ∀ ω, MFIrrev.Equilibrium.expMeasure K ω (Iic T) ≠ ⊤ := fun ω => by
    rw [hms_eq]; exact ENNReal.ofReal_ne_top
  have hms_m : Measurable fun ω => MFIrrev.Equilibrium.expMeasure K ω (Iic T) := by
    simp_rw [hms_eq]; exact ((F_meas hKm T).sub_const 1).ennreal_ofReal
  let ν : Ω → Measure ℝ := fun ω =>
    (1 + MFIrrev.Equilibrium.expMeasure K ω (Iic T))⁻¹ • (MFIrrev.Equilibrium.expMeasure K ω).restrict (Iic T)
  have hν_apply : ∀ ω (s : Set ℝ), ν ω s = (1 + MFIrrev.Equilibrium.expMeasure K ω (Iic T))⁻¹ *
      (MFIrrev.Equilibrium.expMeasure K ω).restrict (Iic T) s := fun ω s => by
    simp only [ν, Measure.smul_apply, smul_eq_mul]
  have hν_univ : ∀ ω, ν ω univ ≤ 1 := fun ω => by
    rw [hν_apply, Measure.restrict_apply_univ]
    rw [ENNReal.inv_mul_le_iff (by simp) (by simp [hms_fin ω])]
    simp
  haveI hνfin : ∀ ω, IsFiniteMeasure (ν ω) := fun ω =>
    ⟨(hν_univ ω).trans_lt ENNReal.one_lt_top⟩
  have hνm : Measurable ν := by
    refine Measurable.measure_of_isPiSystem (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_ ?_
    · rintro s ⟨u, rfl⟩
      simp_rw [hν_apply, Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic]
      refine ((measurable_const.add hms_m).inv).mul ?_
      simp_rw [expMeasure_Iic hK]
      exact ((F_meas hKm _).sub_const 1).ennreal_ofReal
    · simp_rw [hν_apply, Measure.restrict_apply_univ]
      exact ((measurable_const.add hms_m).inv).mul hms_m
  let κ : ProbabilityTheory.Kernel Ω ℝ := ⟨ν, hνm⟩
  haveI : ProbabilityTheory.IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun ω => hν_univ ω⟩⟩
  have hint : Measurable fun ω => ∫⁻ t, (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t ∂κ ω := by
    refine Measurable.lintegral_kernel_prod_right (f := fun ω t =>
      (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t) ?_
    have : Function.uncurry (fun ω t => (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t) =
        fun p : Ω × ℝ => if p.2 ∈ Icc (0 : ℝ) T then f p else 0 := by
      funext p; simp [Function.uncurry, Set.indicator_apply]
    rw [this]
    exact Measurable.ite (measurableSet_Icc.preimage measurable_snd) hf measurable_const
  have heq : ∀ ω, ∫⁻ t in Icc (0 : ℝ) T, f (ω, t) ∂(MFIrrev.Equilibrium.expMeasure K ω) =
      (1 + MFIrrev.Equilibrium.expMeasure K ω (Iic T)) *
        ∫⁻ t, (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t ∂κ ω := by
    intro ω
    show _ = _ * ∫⁻ t, (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t ∂ν ω
    simp only [ν]
    rw [lintegral_smul_measure, lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.2 Icc_subset_Iic_self, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp [hms_fin ω]), one_mul]
  simp_rw [heq]
  exact (measurable_const.add hms_m).mul hint

lemma iUnion_Icc_nat : (⋃ n : ℕ, Icc (0 : ℝ) ((n : ℝ≥0) : ℝ)) = Ici 0 := by
  ext t
  simp only [mem_iUnion, mem_Icc, mem_Ici, NNReal.coe_natCast]
  constructor
  · rintro ⟨n, h, -⟩; exact h
  · intro h; obtain ⟨n, hn⟩ := exists_nat_ge t; exact ⟨n, h, hn⟩

lemma Icc_mono_nat : Monotone fun n : ℕ => Icc (0 : ℝ) ((n : ℝ≥0) : ℝ) := by
  intro a b hab
  apply Icc_subset_Icc le_rfl
  simp only [NNReal.coe_natCast]; exact_mod_cast hab

/-- `∫⁻` over `[0, ∞)` is the supremum of the `∫⁻` over `[0, n]`. -/
lemma lint_Ici_sup (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ t in Ici (0 : ℝ), f t ∂μ = ⨆ n : ℕ, ∫⁻ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), f t ∂μ := by
  rw [← iUnion_Icc_nat]
  exact setLIntegral_iUnion_of_directed f Icc_mono_nat.directed_le

/-- The generic limit `T → ∞` (along integers) behind the verification theorem. -/
theorem lim_generic {Pc : Measure Ω} [IsProbabilityMeasure Pc] (Wn : ℕ → Ω → ℝ)
    (g : Ω → ℝ → ℝ) (circ : ℕ → Ω → ℝ≥0∞) (circI : Ω → ℝ≥0∞) (κ : ℝ)
    (hW1 : ∀ᶠ n in atTop, Integrable (Wn n) Pc)
    (hW2 : Tendsto (fun n => ∫ ω, |Wn n ω| ∂Pc) atTop (𝓝 0))
    (hg : Measurable (Function.uncurry g))
    (hgfin : ∫⁻ ω, (∫⁻ t in Ici (0 : ℝ), ‖g ω t‖ₑ) ∂Pc < ⊤)
    (hcm : ∀ n, Measurable (circ n)) (hcmono : ∀ ω, Monotone fun n => circ n ω)
    (hcsup : ∀ ω, circI ω = ⨆ n, circ n ω) (hcfin : ∫⁻ ω, circI ω ∂Pc < ⊤) :
    Tendsto (fun n : ℕ => ∫ ω, (Wn n ω + (∫ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), g ω t)
        - κ * (circ n ω).toReal) ∂Pc) atTop
      (𝓝 (∫ ω, ((∫ t in Ici (0 : ℝ), g ω t) - κ * (circI ω).toReal) ∂Pc)) := by
  -- measurability
  have hGm : Measurable fun ω => ∫⁻ t in Ici (0 : ℝ), ‖g ω t‖ₑ :=
    (hg.enorm).lintegral_prod_right'
  have hcIm : Measurable circI := by
    have : circI = fun ω => ⨆ n, circ n ω := funext hcsup
    rw [this]; exact Measurable.iSup hcm
  have hAm : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => ∫ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), g ω t) Pc := fun n =>
    (hg.stronglyMeasurable.integral_prod_right
      (ν := (volume : Measure ℝ).restrict (Icc (0 : ℝ) ((n : ℝ≥0) : ℝ)))).aestronglyMeasurable
  have hBm : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => (∫ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), g ω t) - κ * (circ n ω).toReal) Pc := fun n =>
    ((hAm n).sub (((hcm n).ennreal_toReal.const_mul κ).aestronglyMeasurable)).congr
      (ae_of_all _ fun ω => rfl)
  -- a.e. finiteness
  have hGfin : ∀ᵐ ω ∂Pc, ∫⁻ t in Ici (0 : ℝ), ‖g ω t‖ₑ < ⊤ :=
    ae_lt_top hGm hgfin.ne
  have hcfin' : ∀ᵐ ω ∂Pc, circI ω < ⊤ := ae_lt_top hcIm hcfin.ne
  -- the bound
  let H : Ω → ℝ := fun ω => (∫⁻ t in Ici (0 : ℝ), ‖g ω t‖ₑ).toReal + |κ| * (circI ω).toReal
  have hHi : Integrable H Pc :=
    (integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hgfin.ne).add
      ((integrable_toReal_of_lintegral_ne_top hcIm.aemeasurable hcfin.ne).const_mul _)
  have hbound : ∀ n : ℕ, ∀ᵐ ω ∂Pc,
      ‖(∫ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), g ω t) - κ * (circ n ω).toReal‖ ≤ H ω := by
    intro n
    filter_upwards [hGfin, hcfin'] with ω h1 h2
    have e1 : ‖∫ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), g ω t‖ ≤
        (∫⁻ t in Ici (0 : ℝ), ‖g ω t‖ₑ).toReal := by
      refine (norm_integral_le_lintegral_norm _).trans ?_
      refine ENNReal.toReal_mono h1.ne ?_
      calc ∫⁻ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), ENNReal.ofReal ‖g ω t‖
          = ∫⁻ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), ‖g ω t‖ₑ := by
            congr 1; funext t; rw [ofReal_norm_eq_enorm]
        _ ≤ ∫⁻ t in Ici (0 : ℝ), ‖g ω t‖ₑ := lintegral_mono_set Icc_subset_Ici_self
    have e2 : (circ n ω).toReal ≤ (circI ω).toReal := by
      refine ENNReal.toReal_mono h2.ne ?_
      rw [hcsup ω]; exact le_iSup (fun n => circ n ω) n
    have e3 : 0 ≤ (circ n ω).toReal := ENNReal.toReal_nonneg
    calc ‖(∫ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), g ω t) - κ * (circ n ω).toReal‖
        ≤ ‖∫ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), g ω t‖ + ‖κ * (circ n ω).toReal‖ := norm_sub_le _ _
      _ ≤ (∫⁻ t in Ici (0 : ℝ), ‖g ω t‖ₑ).toReal + |κ| * (circI ω).toReal := by
          rw [Real.norm_eq_abs (κ * _), abs_mul, abs_of_nonneg e3]
          exact add_le_add e1 (mul_le_mul_of_nonneg_left e2 (abs_nonneg κ))
  have hlimB : ∀ᵐ ω ∂Pc, Tendsto (fun n : ℕ => (∫ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), g ω t) -
      κ * (circ n ω).toReal) atTop
      (𝓝 ((∫ t in Ici (0 : ℝ), g ω t) - κ * (circI ω).toReal)) := by
    filter_upwards [hGfin, hcfin'] with ω h1 h2
    refine Tendsto.sub ?_ ?_
    · have hint : IntegrableOn (g ω) (⋃ n : ℕ, Icc (0 : ℝ) ((n : ℝ≥0) : ℝ)) := by
        rw [iUnion_Icc_nat]
        refine ⟨(hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
        exact h1
      have := tendsto_setIntegral_of_monotone (fun n => measurableSet_Icc) Icc_mono_nat hint
      rwa [iUnion_Icc_nat] at this
    · refine Tendsto.const_mul κ ?_
      have hsup : Tendsto (fun n => circ n ω) atTop (𝓝 (circI ω)) := by
        rw [hcsup ω]; exact tendsto_atTop_iSup (hcmono ω)
      exact (ENNReal.tendsto_toReal h2.ne).comp hsup
  have hB : Tendsto (fun n : ℕ => ∫ ω, ((∫ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), g ω t) -
      κ * (circ n ω).toReal) ∂Pc) atTop
      (𝓝 (∫ ω, ((∫ t in Ici (0 : ℝ), g ω t) - κ * (circI ω).toReal) ∂Pc)) :=
    tendsto_integral_of_dominated_convergence H hBm hHi hbound hlimB
  have hBi : ∀ n : ℕ, Integrable (fun ω => (∫ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), g ω t) -
      κ * (circ n ω).toReal) Pc := fun n => hHi.mono' (hBm n) (hbound n)
  have hWlim : Tendsto (fun n => ∫ ω, Wn n ω ∂Pc) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW2
      (fun n => norm_nonneg _) (fun n => ?_)
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rfl
  have hsum := hWlim.add hB
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hW1] with n hn
  rw [← integral_add hn (hBi n)]
  congr 1; funext ω; ring

end VRA

section VRB

theorem lim_main (m : Params) (hρ : 0 < m.ρ) (hcc : 0 ≤ m.c) {P : Measure Ω} {S : Setting Ω}
    (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (w : ℝ → Fin 2 → ℝ) (hw : ∀ j, ContinuousOn (fun y => w y j) (Ici 0))
    (hgr : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ) (hI : IsAdmissible m P S x i I) :
    Tendsto (fun n : ℕ => ∫ ω, (Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) *
          w (X m S x I (n : ℝ≥0) ω) (S.ε (n : ℝ≥0) ω)
        + (∫ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ), Real.exp (-m.ρ * t) *
            (eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω - m.c * X m S x I t.toNNReal ω ^ 2))
        - m.κ * (∫⁻ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ),
            ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω)).toReal)
      ∂(Pcond P S i)) atTop (𝓝 (J m P S x i Q I)) := by
  haveI : IsProbabilityMeasure (Pcond P S i) := pcond_prob m hS i
  have hR := reg_of m P S hS
  have hIc := hI.1
  have hKm : ∀ t, Measurable (I t) := fun t => (hIc.1 t).mono (S.ℱ.le t) le_rfl
  obtain ⟨K, hK0, hK⟩ := hgr
  have hYj : Measurable fun p : Ω × ℝ => Y m S x p.2.toNNReal p.1 :=
    (Y_meas m hR x).comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hIj : Measurable fun p : Ω × ℝ => I p.2.toNNReal p.1 :=
    (ctrl_meas I hKm hIc.2.2.2).comp measurable_swap
  have hXj : Measurable fun p : Ω × ℝ => X m S x I p.2.toNNReal p.1 := by
    have : (fun p : Ω × ℝ => X m S x I p.2.toNNReal p.1) =
        fun p => Y m S x p.2.toNNReal p.1 * Real.exp (I p.2.toNNReal p.1) :=
      funext fun p => X_eq m x I _ _
    rw [this]; exact hYj.mul hIj.exp
  have hEj : Measurable fun p : Ω × ℝ => eta m Q (S.ε p.2.toNNReal p.1) :=
    (epsG_meas S hR.adapt hR.rc (eta m Q)).comp measurable_swap
  have hXn : ∀ T : ℝ≥0, Measurable (X m S x I T) := fun T => by
    have : X m S x I T = fun ω => Y m S x T ω * Real.exp (I T ω) :=
      funext fun ω => X_eq m x I T ω
    rw [this]
    exact ((Y_meas m hR x).comp (measurable_const.prodMk measurable_id)).mul (hKm T).exp
  have hXpos : ∀ T ω, 0 < X m S x I T ω := fun T ω => by unfold X; positivity
  -- the time-integrand
  obtain ⟨ηm, hηm⟩ : ∃ ηm : ℝ, ηm = |eta m Q 0| + |eta m Q 1| := ⟨_, rfl⟩
  have hη : ∀ j, |eta m Q j| ≤ ηm := fun j => by rw [hηm]; exact epsG_bdd (eta m Q) j
  have hηm0 : 0 ≤ ηm := by rw [hηm]; positivity
  obtain ⟨L, hL⟩ : ∃ L : Ω → ℝ≥0∞, L = fun ω => ∫⁻ t in Ici (0 : ℝ),
      ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2) := ⟨_, rfl⟩
  have hadm2 := hI.2.2
  have hLfin : ∫⁻ ω, L ω ∂(Pcond P S i) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hadm2
    rw [hL]; exact le_self_add
  have hCfin : ∫⁻ ω, circInt m S x I m.ρ ω ∂(Pcond P S i) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hadm2
    exact le_add_self
  -- exponential integrability on [0, ∞)
  have hexpI : IntegrableOn (fun t : ℝ => ηm * Real.exp (-m.ρ * t)) (Ici 0) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (f := fun t : ℝ => Real.exp (-m.ρ * t)) (by simp)).2
      (exp_neg_integrableOn_Ioi 0 hρ)).const_mul ηm
  have hE0 : ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (ηm * Real.exp (-m.ρ * t)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => by positivity)).1 hexpI.2
  have hgfin : ∫⁻ ω, (∫⁻ t in Ici (0 : ℝ), ‖Real.exp (-m.ρ * t) *
      (eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω -
        m.c * X m S x I t.toNNReal ω ^ 2)‖ₑ) ∂(Pcond P S i) < ⊤ := by
    have hpt : ∀ ω, (∫⁻ t in Ici (0 : ℝ), ‖Real.exp (-m.ρ * t) *
        (eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω -
          m.c * X m S x I t.toNNReal ω ^ 2)‖ₑ) ≤
        (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (ηm * Real.exp (-m.ρ * t))) +
          ENNReal.ofReal (ηm + m.c) * L ω := by
      intro ω
      rw [hL]; dsimp only
      have hmf : Measurable fun t : ℝ => ENNReal.ofReal (ηm * Real.exp (-m.ρ * t)) :=
        (measurable_const.mul (measurable_const.mul measurable_id).exp).ennreal_ofReal
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hmf]
      refine lintegral_mono fun t => ?_
      have hX0 := (hXpos t.toNNReal ω).le
      set Xv := X m S x I t.toNNReal ω
      have he := Real.exp_pos (-m.ρ * t)
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_mul, abs_of_pos he]
      have h1 : |eta m Q (S.ε t.toNNReal ω) * Xv - m.c * Xv ^ 2| ≤ ηm * (1 + Xv ^ 2) + m.c * Xv ^ 2 := by
        have := hη (S.ε t.toNNReal ω)
        have hX1 : Xv ≤ 1 + Xv ^ 2 := by nlinarith [sq_nonneg (Xv - 1)]
        calc |eta m Q (S.ε t.toNNReal ω) * Xv - m.c * Xv ^ 2|
            ≤ |eta m Q (S.ε t.toNNReal ω) * Xv| + |m.c * Xv ^ 2| := abs_sub _ _
          _ = |eta m Q (S.ε t.toNNReal ω)| * Xv + m.c * Xv ^ 2 := by
              rw [abs_mul, abs_of_nonneg hX0, abs_of_nonneg (mul_nonneg hcc (sq_nonneg _))]
          _ ≤ ηm * (1 + Xv ^ 2) + m.c * Xv ^ 2 := by
              have := mul_le_mul this hX1 hX0 hηm0
              linarith
      calc Real.exp (-m.ρ * t) * |eta m Q (S.ε t.toNNReal ω) * Xv - m.c * Xv ^ 2|
          ≤ Real.exp (-m.ρ * t) * (ηm * (1 + Xv ^ 2) + m.c * Xv ^ 2) :=
            mul_le_mul_of_nonneg_left h1 he.le
        _ = ηm * Real.exp (-m.ρ * t) + (ηm + m.c) * (Real.exp (-m.ρ * t) * Xv ^ 2) := by ring
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.2 ⟨hE0, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLfin⟩
  -- the transversality part
  have htr : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) *
      X m S x I (n : ℝ≥0) ω ^ 2) ∂(Pcond P S i)) atTop (𝓝 0) :=
    hI.2.1.comp tendsto_natCast_atTop_atTop
  have hfinEv : ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) *
      X m S x I (n : ℝ≥0) ω ^ 2) ∂(Pcond P S i) < ⊤ :=
    htr.eventually (eventually_lt_nhds ENNReal.zero_lt_top)
  have hWm : ∀ n : ℕ, Measurable fun ω => Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) *
      w (X m S x I (n : ℝ≥0) ω) (S.ε (n : ℝ≥0) ω) := fun n =>
    (wcomp_meas w hw (hXn _) (fun ω => (hXpos _ ω).le)
      ((hR.adapt _).mono (S.ℱ.le _) le_rfl)).const_mul _
  have hsqI : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) *
      X m S x I (n : ℝ≥0) ω ^ 2) ∂(Pcond P S i) < ⊤ →
      Integrable (fun ω => Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) * X m S x I (n : ℝ≥0) ω ^ 2)
        (Pcond P S i) := fun n h =>
    ⟨(((hXn _).pow_const 2).const_mul _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => by positivity)).2 h⟩
  have hWb : ∀ (n : ℕ) ω, |Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) *
      w (X m S x I (n : ℝ≥0) ω) (S.ε (n : ℝ≥0) ω)| ≤
      K * (Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) +
        Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) * X m S x I (n : ℝ≥0) ω ^ 2) := by
    intro n ω
    have h := hK (S.ε (n : ℝ≥0) ω) (X m S x I (n : ℝ≥0) ω) (hXpos (n : ℝ≥0) ω).le
    rw [sq_abs] at h
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) * |w (X m S x I (n : ℝ≥0) ω) (S.ε (n : ℝ≥0) ω)|
        ≤ Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) * (K * (1 + X m S x I (n : ℝ≥0) ω ^ 2)) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by ring
  have hW1 : ∀ᶠ n : ℕ in atTop, Integrable (fun ω => Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) *
      w (X m S x I (n : ℝ≥0) ω) (S.ε (n : ℝ≥0) ω)) (Pcond P S i) := by
    filter_upwards [hfinEv] with n hn
    exact (((integrable_const _).add (hsqI n hn)).const_mul K).mono' (hWm n).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hWb n ω)
  have hexp0 : Tendsto (fun n : ℕ => Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ))) atTop (𝓝 0) := by
    simp_rw [NNReal.coe_natCast]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
  have hW2 : Tendsto (fun n : ℕ => ∫ ω, |Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) *
      w (X m S x I (n : ℝ≥0) ω) (S.ε (n : ℝ≥0) ω)| ∂(Pcond P S i)) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => K * (Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) +
        (∫⁻ ω, ENNReal.ofReal (Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) *
          X m S x I (n : ℝ≥0) ω ^ 2) ∂(Pcond P S i)).toReal)) atTop (𝓝 (K * (0 + 0))) :=
      (hexp0.add ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htr)).const_mul K
    rw [add_zero, mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun n => integral_nonneg fun ω => abs_nonneg _) ?_
    filter_upwards [hfinEv] with n hn
    have hi := hsqI n hn
    calc ∫ ω, |Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) *
          w (X m S x I (n : ℝ≥0) ω) (S.ε (n : ℝ≥0) ω)| ∂(Pcond P S i)
        ≤ ∫ ω, K * (Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) +
            Real.exp (-m.ρ * ((n : ℝ≥0) : ℝ)) * X m S x I (n : ℝ≥0) ω ^ 2) ∂(Pcond P S i) :=
          integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
            (((integrable_const _).add hi).const_mul K) (ae_of_all _ fun ω => hWb n ω)
      _ = _ := by
          rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const,
            integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => by positivity)
              hi.aestronglyMeasurable]
          simp
  -- assemble
  have hgm : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) => Real.exp (-m.ρ * t) *
      (eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω - m.c * X m S x I t.toNNReal ω ^ 2)) := by
    change Measurable fun p : Ω × ℝ => Real.exp (-m.ρ * p.2) *
      (eta m Q (S.ε p.2.toNNReal p.1) * X m S x I p.2.toNNReal p.1 -
        m.c * X m S x I p.2.toNNReal p.1 ^ 2)
    exact (measurable_const.mul measurable_snd).exp.mul ((hEj.mul hXj).sub ((hXj.pow_const 2).const_mul _))
  have hfm : Measurable fun p : Ω × ℝ => ENNReal.ofReal (Real.exp (-m.ρ * p.2) * Y m S x p.2.toNNReal p.1) :=
    ((measurable_const.mul measurable_snd).exp.mul hYj).ennreal_ofReal
  have hcm : ∀ n : ℕ, Measurable fun ω => ∫⁻ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ),
      ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) := fun n =>
    circT_meas hIc _ hfm _
  have hcmono : ∀ ω, Monotone fun n : ℕ => ∫⁻ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ),
      ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) :=
    fun ω a b hab => lintegral_mono_set (Icc_mono_nat hab)
  have hcsup : ∀ ω, circInt m S x I m.ρ ω = ⨆ n : ℕ, ∫⁻ t in Icc (0 : ℝ) ((n : ℝ≥0) : ℝ),
      ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) := by
    intro ω
    unfold circInt
    exact lint_Ici_sup _ _ ((measurable_const.mul measurable_id).exp.mul
      ((Y_meas m hR x).comp ((measurable_real_toNNReal).prodMk measurable_const))).ennreal_ofReal
  exact lim_generic _ _ _ _ m.κ hW1 hW2 hgm hgfin hcm hcmono hcsup hCfin

end VRB

end MFIrrevVR

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (h49 : ∀ j, ∀ y : ℝ, 0 < y → (deriv (fun z => w z j) y < m.κ ↔ a j < y))
    (h410_1 : ∀ j, ∀ y : ℝ, 0 < y → y < a j →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 ≤ 0)
    (h410_2 : ∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 = 0)
    (h410_3 : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y - m.κ = 0)
    (h410_4 : ∀ j, ∀ y : ℝ, 0 < y → a j < y → deriv (fun z => w z j) y - m.κ < 0) :
    ∀ x : ℝ, 0 < x → ∀ i : Fin 2,
      J m P S x i Q (barrier m S a x) = w x i ∧
      ∀ I, IsAdmissible m P S x i I → J m P S x i Q I ≤ w x i := by
  intro x hx i
  have hwc : ∀ j, ContinuousOn (fun y => w y j) (Ici 0) := fun j => (hw_smooth j).continuousOn
  have hderiv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ := by
    intro j y hy
    rcases le_or_gt y (a j) with h | h
    · linarith [h410_3 j y hy h]
    · linarith [h410_4 j y hy h]
  have hhjb : ∀ j, ∀ y : ℝ, 0 < y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 ≤ 0 := by
    intro j y hy
    rcases lt_or_ge y (a j) with h | h
    · exact h410_1 j y hy h
    · exact (h410_2 j y hy h).le
  have hflat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y = m.κ := by
    intro j y hy h; linarith [h410_3 j y hy h]
  refine ⟨?_, fun I hI => ?_⟩
  · have hadm := barrier_admissible m hδ hρ hA21 P S hS a ha x hx i
    have hlim := MFIrrevVR.lim_main m hρ hc.le hS Q w hwc hw_growth x hx i _ hadm
    have heq := fun n : ℕ => verif_finite_eq_barrier m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS
      Q hQ w hw_smooth hw_growth a ha h410_2 hflat hderiv x hx i hadm (n : ℝ≥0)
    exact (tendsto_nhds_unique tendsto_const_nhds (hlim.congr heq)).symm
  · have hlim := MFIrrevVR.lim_main m hρ hc.le hS Q w hwc hw_growth x hx i I hI
    exact le_of_tendsto' hlim fun n => verif_finite_le m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21
      P S hS Q hQ w hw_smooth hw_growth hderiv hhjb x hx i I hI (n : ℝ≥0)
