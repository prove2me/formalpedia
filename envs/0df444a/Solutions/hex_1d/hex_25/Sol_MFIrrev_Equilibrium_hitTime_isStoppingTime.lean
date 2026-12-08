-- Prove2me | solution 1 for MFIrrev.Equilibrium.hitTime_isStoppingTime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:38:27.329898+00:00
-- url     : https://prove2.me/submissions/f229f0d2-eedc-4d71-ae01-2a90ff2b0c09

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_33.hex_b9.Thm_MFIrrev_Equilibrium_ito_exp_martingale
import Theorems.hex_db.hex_1f.Thm_EthierKurtz_rightCont_martingale_stopped

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevDYN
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

section Dyn

/-- The regime path stopped at a deterministic time `u` is jointly measurable for any σ-algebra
that makes `ε_t`, `t ≤ u`, measurable. -/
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

/-- pull-out property of a martingale against a bounded `ℱ_i`-measurable factor -/
lemma mart_pull {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {H : Ω → ℝ} {i k : ℝ≥0} (hik : i ≤ k)
    (hH : StronglyMeasurable[ℱ i] H) (K : ℝ) (hK : ∀ ω, ‖H ω‖ ≤ K) :
    ∫ ω, H ω * N k ω ∂P = ∫ ω, H ω * N i ω ∂P := by
  have hHm : AEStronglyMeasurable H P := (hH.mono (ℱ.le i)).aestronglyMeasurable
  have hint : Integrable (H * N k) P :=
    (hN.integrable k).bdd_mul hHm (Eventually.of_forall hK)
  calc ∫ ω, H ω * N k ω ∂P = ∫ ω, (H * N k) ω ∂P := rfl
    _ = ∫ ω, (P[H * N k | ℱ i]) ω ∂P := (integral_condExp (ℱ.le i)).symm
    _ = ∫ ω, (H * P[N k | ℱ i]) ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hH hint (hN.integrable k))
    _ = ∫ ω, H ω * N i ω ∂P :=
        integral_congr_ae ((hN.condExp_ae_eq hik).mono fun ω h => by
          simp only [Pi.mul_apply, h])

variable (m : Params) {S : Setting Ω}

/-- the exponential martingale `ℰ^{(q)}_t = exp(q M_t − q²/2 ⟨M⟩_t)` -/
noncomputable def EE (S : Setting Ω) (q : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω)

/-- the finite-variation factor `D_t = exp(−(r+qδ)t + (q²+q)/2 ⟨M⟩_t)` -/
noncomputable def DD (S : Setting Ω) (q r : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(r + q * m.δ) * t + (q ^ 2 + q) / 2 * sigSqInt m S t ω)

/-- `c_q(i) = r + qδ − (q²+q)/2 σ_i²` -/
noncomputable def cc (q r : ℝ) (i : Fin 2) : ℝ := r + q * m.δ - (q ^ 2 + q) / 2 * m.σ i ^ 2

noncomputable def KD (q r : ℝ) (T : ℝ≥0) : ℝ :=
  (|cc m q r 0| + |cc m q r 1|) *
    Real.exp (|r + q * m.δ| * T + |(q ^ 2 + q) / 2| * (smax m * T))

lemma pw_fac (S : Setting Ω) (q r : ℝ) (t : ℝ≥0) (ω : Ω) :
    Real.exp (-r * (t : ℝ)) * Xbar m S 1 t ω ^ q = EE m S q t ω * DD m S q r t ω := by
  unfold EE DD Xbar
  rw [one_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma DD_cont (hR : Reg S) (q r : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => DD m S q r t ω := by
  unfold DD; have := sigSqInt_cont m hR ω; fun_prop

lemma EE_cont (hR : Reg S) (q : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => EE m S q t ω := by
  unfold EE; have := sigSqInt_cont m hR ω; have := hR.Mcont ω; fun_prop

lemma EE_jm (hR : Reg S) (q : ℝ) : Measurable fun p : ℝ≥0 × Ω => EE m S q p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => EE m S q t ω)
    (EE_cont m hR q) (fun t => by
      unfold EE
      have := sigSqInt_meas m hR t
      have := hR.Mmeas t
      fun_prop)

lemma DD_jm (hR : Reg S) (q r : ℝ) : Measurable fun p : ℝ≥0 × Ω => DD m S q r p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => DD m S q r t ω)
    (DD_cont m hR q r) (fun t => by
      unfold DD
      have := sigSqInt_meas m hR t
      fun_prop)

lemma EE_pos (q : ℝ) (t : ℝ≥0) (ω : Ω) : 0 < EE m S q t ω := by unfold EE; positivity

lemma DD_pos (q r : ℝ) (t : ℝ≥0) (ω : Ω) : 0 < DD m S q r t ω := by unfold DD; positivity

lemma smax_nonneg : 0 ≤ smax m := le_max_of_le_left (sq_nonneg _)

lemma sig_nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ sigSqInt m S t ω := by
  unfold sigSqInt
  exact intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) (fun s _ => sq_nonneg _)

lemma DD_le (hR : Reg S) (q r : ℝ) (T t : ℝ≥0) (htT : t ≤ T) (ω : Ω) :
    DD m S q r t ω ≤ Real.exp (|r + q * m.δ| * T + |(q ^ 2 + q) / 2| * (smax m * T)) := by
  unfold DD
  apply Real.exp_le_exp.2
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  have htT' : (t : ℝ) ≤ T := by exact_mod_cast htT
  have hS0 := sig_nonneg m (S := S) t ω
  have hST : sigSqInt m S t ω ≤ smax m * T :=
    (sigSqInt_le m hR t ω).trans (mul_le_mul_of_nonneg_left htT' (smax_nonneg m))
  set a := r + q * m.δ
  set k := (q ^ 2 + q) / 2
  have h1 : -a * t ≤ |a| * T := by
    have := neg_abs_le a
    have := abs_nonneg a
    nlinarith
  have h2 : k * sigSqInt m S t ω ≤ |k| * (smax m * T) := by
    have e1 := mul_le_mul_of_nonneg_right (le_abs_self k) hS0
    have e2 := mul_le_mul_of_nonneg_left hST (abs_nonneg k)
    linarith
  linarith

lemma ccD_le (hR : Reg S) (q r : ℝ) (T t : ℝ≥0) (htT : t ≤ T) (i : Fin 2) (ω : Ω) :
    |cc m q r i * DD m S q r t ω| ≤ KD m q r T := by
  rw [abs_mul, abs_of_pos (DD_pos m q r t ω)]
  exact mul_le_mul (epsG_bdd (cc m q r) i) (DD_le m hR q r T t htT ω)
    (DD_pos m q r t ω).le (by positivity)

lemma KD_nonneg (q r : ℝ) (T : ℝ≥0) : 0 ≤ KD m q r T := by unfold KD; positivity

/-- `Σ` has right derivative `σ²_{ε_x}`, exactly, on a right neighbourhood of `x`. -/
lemma sig_rderiv (hR : Reg S) (ω : Ω) (x : ℝ) (hx : 0 ≤ x) :
    ∃ h : ℝ, 0 < h ∧ ∀ y, x ≤ y → y < x + h →
      sigSqInt m S y.toNNReal ω =
        sigSqInt m S x.toNNReal ω + (y - x) * m.σ (S.ε x.toNNReal ω) ^ 2 := by
  obtain ⟨h, hh, hc⟩ := hR.rc ω x.toNNReal
  refine ⟨h, by exact_mod_cast hh, fun y hxy hy => ?_⟩
  have hy0 : 0 ≤ y := hx.trans hxy
  unfold sigSqInt
  rw [Real.coe_toNNReal _ hy0, Real.coe_toNNReal _ hx,
    ← intervalIntegral.integral_add_adjacent_intervals (sigSq_ii m hR ω 0 x)
      (sigSq_ii m hR ω x y)]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun _ => m.σ (S.ε x.toNNReal ω) ^ 2)]
  · simp [intervalIntegral.integral_const, smul_eq_mul]
  · intro w hw
    rw [uIcc_of_le hxy] at hw
    simp only
    rw [hc w.toNNReal (Real.toNNReal_le_toNNReal hw.1)]
    have : w < x + h := lt_of_le_of_lt hw.2 hy
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hx.trans hw.1), NNReal.coe_add,
      Real.coe_toNNReal _ hx]
    exact this

lemma DD_rderiv (hR : Reg S) (q r : ℝ) (ω : Ω) (x : ℝ) (hx : 0 < x) :
    HasDerivWithinAt (fun y : ℝ => DD m S q r y.toNNReal ω)
      (-(cc m q r (S.ε x.toNNReal ω)) * DD m S q r x.toNNReal ω) (Ioi x) x := by
  obtain ⟨h, hh, hc⟩ := sig_rderiv m hR ω x hx.le
  have hd : HasDerivAt (fun y : ℝ =>
      Real.exp ((q ^ 2 + q) / 2 * (sigSqInt m S x.toNNReal ω - x * m.σ (S.ε x.toNNReal ω) ^ 2)
        + (-(r + q * m.δ) + (q ^ 2 + q) / 2 * m.σ (S.ε x.toNNReal ω) ^ 2) * y))
      (Real.exp ((q ^ 2 + q) / 2 * (sigSqInt m S x.toNNReal ω - x * m.σ (S.ε x.toNNReal ω) ^ 2)
        + (-(r + q * m.δ) + (q ^ 2 + q) / 2 * m.σ (S.ε x.toNNReal ω) ^ 2) * x)
        * ((-(r + q * m.δ) + (q ^ 2 + q) / 2 * m.σ (S.ε x.toNNReal ω) ^ 2) * 1)) x :=
    (((hasDerivAt_id' x).const_mul _).const_add _).exp
  have hfx : ∀ y, x ≤ y → y < x + h → DD m S q r y.toNNReal ω =
      Real.exp ((q ^ 2 + q) / 2 * (sigSqInt m S x.toNNReal ω - x * m.σ (S.ε x.toNNReal ω) ^ 2)
        + (-(r + q * m.δ) + (q ^ 2 + q) / 2 * m.σ (S.ε x.toNNReal ω) ^ 2) * y) := by
    intro y h1 h2
    unfold DD
    rw [hc y h1 h2, Real.coe_toNNReal _ (hx.le.trans h1)]
    congr 1; ring
  refine (hd.hasDerivWithinAt.congr_of_eventuallyEq ?_
    (hfx x le_rfl (by linarith))).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhdsGT (show x < x + h by linarith)] with y hy
    exact hfx y hy.1.le hy.2
  · rw [← hfx x le_rfl (by linarith)]; unfold cc; ring

lemma cc_ii (hR : Reg S) (q r : ℝ) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => cc m q r (S.ε u.toNNReal ω)) volume a b :=
  intervalIntegrable_of_bdd (epsG_path hR (cc m q r) ω) _ (fun _ => epsG_bdd (cc m q r) _) a b

lemma ccD_ii (hR : Reg S) (q r : ℝ) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω)
      volume a b :=
  (cc_ii m hR q r ω a b).mul_continuousOn
    ((DD_cont m hR q r ω).comp continuous_real_toNNReal).continuousOn

lemma ccDE_ii (hR : Reg S) (q r : ℝ) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω
      * EE m S q u.toNNReal ω) volume a b :=
  (ccD_ii m hR q r ω a b).mul_continuousOn
    ((EE_cont m hR q ω).comp continuous_real_toNNReal).continuousOn

/-- `D_s = 1 − ∫₀ˢ c_q(ε_u) D_u du` -/
lemma D_ftc (hR : Reg S) (q r : ℝ) (ω : Ω) (s : ℝ) (hs : 0 ≤ s) :
    DD m S q r s.toNNReal ω =
      1 - ∫ u in (0 : ℝ)..s, cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω := by
  have hcont : Continuous fun y : ℝ => DD m S q r y.toNNReal ω :=
    (DD_cont m hR q r ω).comp continuous_real_toNNReal
  have hii : IntervalIntegrable
      (fun u : ℝ => -(cc m q r (S.ε u.toNNReal ω)) * DD m S q r u.toNNReal ω) volume 0 s := by
    have := (ccD_ii m hR q r ω 0 s).neg
    refine this.congr (fun u _ => ?_)
    simp only [Pi.neg_apply]; ring
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs hcont.continuousOn
    (fun x hx => DD_rderiv m hR q r ω x hx.1) hii
  have h0 : DD m S q r (0 : ℝ).toNNReal ω = 1 := by
    unfold DD sigSqInt; simp
  rw [h0] at this
  have hneg : ∫ u in (0 : ℝ)..s, -(cc m q r (S.ε u.toNNReal ω)) * DD m S q r u.toNNReal ω =
      -∫ u in (0 : ℝ)..s, cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω := by
    rw [← intervalIntegral.integral_neg]; congr 1; funext u; ring
  linarith

/-- The pathwise identity behind Dynkin's formula. -/
lemma pw_main (hR : Reg S) (q r : ℝ) (ω : Ω) (t T : ℝ≥0) (htT : t ≤ T) :
    Real.exp (-r * (t : ℝ)) * Xbar m S 1 t ω ^ q +
      ∫ s in (0 : ℝ)..(t : ℝ), (r + q * m.δ - (q ^ 2 + q) / 2 * m.σ (S.ε s.toNNReal ω) ^ 2) *
        (Real.exp (-r * s) * Xbar m S 1 s.toNNReal ω ^ q)
    = EE m S q t ω + ∫ u in Ioc (0 : ℝ) T, (if u < (t : ℝ) then
        cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          (EE m S q u.toNNReal ω - EE m S q t ω) else 0) := by
  have hint : ∫ s in (0 : ℝ)..(t : ℝ),
      (r + q * m.δ - (q ^ 2 + q) / 2 * m.σ (S.ε s.toNNReal ω) ^ 2) *
        (Real.exp (-r * s) * Xbar m S 1 s.toNNReal ω ^ q) =
      ∫ s in (0 : ℝ)..(t : ℝ), cc m q r (S.ε s.toNNReal ω) * DD m S q r s.toNNReal ω *
        EE m S q s.toNNReal ω := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
    have := pw_fac m S q r s.toNNReal ω
    rw [Real.coe_toNNReal _ hs.1] at this
    simp only [this, cc]; ring
  have hD := D_ftc m hR q r ω t t.coe_nonneg
  rw [Real.toNNReal_coe] at hD
  rw [pw_fac, hint, hD]
  have htT' : (t : ℝ) ≤ T := by exact_mod_cast htT
  have hset : ∫ u in Ioc (0 : ℝ) T, (if u < (t : ℝ) then
        cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          (EE m S q u.toNNReal ω - EE m S q t ω) else 0) =
      ∫ u in (0 : ℝ)..(t : ℝ), cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          (EE m S q u.toNNReal ω - EE m S q t ω) := by
    have e1 : (fun u : ℝ => if u < (t : ℝ) then
        cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          (EE m S q u.toNNReal ω - EE m S q t ω) else 0) =
        (Iio (t : ℝ)).indicator (fun u => cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          (EE m S q u.toNNReal ω - EE m S q t ω)) := by
      funext u
      by_cases hu : u < (t : ℝ) <;> simp [hu]
    rw [e1, setIntegral_indicator measurableSet_Iio,
      intervalIntegral.integral_of_le t.coe_nonneg, integral_Ioc_eq_integral_Ioo]
    rw [show Ioc (0 : ℝ) T ∩ Iio (t : ℝ) = Ioo 0 (t : ℝ) from ?_]
    ext u
    simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
  rw [hset]
  have hsplit : ∫ u in (0 : ℝ)..(t : ℝ), cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          (EE m S q u.toNNReal ω - EE m S q t ω) =
      (∫ u in (0 : ℝ)..(t : ℝ), cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          EE m S q u.toNNReal ω) -
      (∫ u in (0 : ℝ)..(t : ℝ), cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω) *
          EE m S q t ω := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub
      (ccDE_ii m hR q r ω _ _) ((ccD_ii m hR q r ω _ _).mul_const _)]
    congr 1; funext u; ring
  rw [hsplit]
  ring

end Dyn

section DIP1
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

noncomputable def smin : ℝ := min (m.σ 0 ^ 2) (m.σ 1 ^ 2)

lemma smin_pos (hσ : ∀ j, 0 < m.σ j) : 0 < smin m :=
  lt_min (pow_pos (hσ 0) 2) (pow_pos (hσ 1) 2)

lemma smin_le (j : Fin 2) : smin m ≤ m.σ j ^ 2 := by
  fin_cases j
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma smin_le_smax : smin m ≤ smax m := (min_le_left _ _).trans (le_max_left _ _)

/-- the increment of `⟨M⟩` over `[s, t]` lies between `smin (t-s)` and `smax (t-s)` -/
lemma sig_diff (hR : Reg S) (s t : ℝ≥0) (hst : s ≤ t) (ω : Ω) :
    smin m * ((t : ℝ) - s) ≤ sigSqInt m S t ω - sigSqInt m S s ω ∧
      sigSqInt m S t ω - sigSqInt m S s ω ≤ smax m * ((t : ℝ) - s) := by
  have hst' : (s : ℝ) ≤ t := hst
  have he : sigSqInt m S t ω - sigSqInt m S s ω =
      ∫ u in (s : ℝ)..(t : ℝ), m.σ (S.ε u.toNNReal ω) ^ 2 := by
    unfold sigSqInt
    rw [intervalIntegral.integral_interval_sub_left (sigSq_ii m hR ω 0 t) (sigSq_ii m hR ω 0 s)]
  rw [he]
  constructor
  · have h := intervalIntegral.integral_mono_on hst' (intervalIntegrable_const (c := smin m))
      (sigSq_ii m hR ω s t) (fun u _ => smin_le m _)
    simpa [mul_comm] using h
  · have h := intervalIntegral.integral_mono_on hst' (sigSq_ii m hR ω s t)
      (intervalIntegrable_const (c := smax m)) (fun u _ => sig_le m _)
    simpa [mul_comm] using h

lemma EE_mart (hS : IsSetting m P S) (q : ℝ) : Martingale (EE m S q) S.ℱ P :=
  ito_exp_martingale m P S hS q

/-- conditional unit mean of the exponential increment on a set of `𝓕_s` where `M_s` is bounded -/
lemma mom_id (hS : IsSetting m P S) (q : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ s] A) (K : ℝ) (hAK : ∀ ω ∈ A, |S.M s ω| ≤ K) :
    Integrable (A.indicator fun ω => Real.exp (q * (S.M t ω - S.M s ω)
        - q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) P ∧
    ∫ ω, A.indicator (fun ω => Real.exp (q * (S.M t ω - S.M s ω)
      - q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) ω ∂P = (P A).toReal := by
  haveI := hS.1
  have hR := reg_of m P S hS
  have hN := EE_mart m hS q
  set H : Ω → ℝ := A.indicator fun ω => 1 / EE m S q s ω with hH
  have hHm : StronglyMeasurable[S.ℱ s] H := by
    have : Measurable[S.ℱ s] fun ω => 1 / EE m S q s ω :=
      (measurable_const.div (hN.1 s).measurable)
    exact (this.indicator hA).stronglyMeasurable
  set B : ℝ := Real.exp (|q| * K + q ^ 2 / 2 * (smax m * s)) with hB
  have hHb : ∀ ω, ‖H ω‖ ≤ B := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [hH, indicator_of_mem hω, Real.norm_eq_abs, abs_of_pos (by unfold EE; positivity)]
      unfold EE
      rw [one_div, ← Real.exp_neg]
      apply Real.exp_le_exp.2
      have h1 : -(q * S.M s ω) ≤ |q| * K := by
        have := neg_abs_le (q * S.M s ω)
        rw [abs_mul] at this
        nlinarith [abs_nonneg q, hAK ω hω]
      have h2 := sigSqInt_le m hR s ω
      have h3 : 0 ≤ q ^ 2 / 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    · rw [hH, indicator_of_notMem hω, norm_zero]; positivity
  have hpull := mart_pull hN hst hHm B hHb
  have e1 : (fun ω => H ω * EE m S q t ω) = A.indicator fun ω => Real.exp (q * (S.M t ω - S.M s ω)
      - q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω)) := by
    funext ω
    by_cases hω : ω ∈ A
    · rw [hH, indicator_of_mem hω, indicator_of_mem hω]
      unfold EE
      rw [one_div_mul_eq_div, ← Real.exp_sub]
      congr 1; ring
    · rw [hH, indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
  have e2 : (fun ω => H ω * EE m S q s ω) = A.indicator fun _ => (1 : ℝ) := by
    funext ω
    by_cases hω : ω ∈ A
    · rw [hH, indicator_of_mem hω, indicator_of_mem hω]
      have : EE m S q s ω ≠ 0 := by unfold EE; positivity
      field_simp
    · rw [hH, indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
  have hAm : MeasurableSet A := S.ℱ.le s A hA
  have hint : Integrable (fun ω => H ω * EE m S q t ω) P :=
    (hN.integrable t).bdd_mul (hHm.mono (S.ℱ.le s)).aestronglyMeasurable (Eventually.of_forall hHb)
  rw [e1] at hint hpull
  refine ⟨hint, ?_⟩
  rw [hpull, e2, show (A.indicator fun _ => (1 : ℝ)) = A.indicator 1 from rfl,
    integral_indicator_one hAm]
  simp [Measure.real]

/-- two-sided conditional exponential moment bounds for the increment of `M` -/
lemma mom_bounds (hS : IsSetting m P S) (q : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ s] A) (K : ℝ) (hAK : ∀ ω ∈ A, |S.M s ω| ≤ K) :
    Integrable (A.indicator fun ω => Real.exp (q * (S.M t ω - S.M s ω))) P ∧
    Real.exp (q ^ 2 / 2 * (smin m * ((t : ℝ) - s))) * (P A).toReal ≤
      ∫ ω, A.indicator (fun ω => Real.exp (q * (S.M t ω - S.M s ω))) ω ∂P ∧
    ∫ ω, A.indicator (fun ω => Real.exp (q * (S.M t ω - S.M s ω))) ω ∂P ≤
      Real.exp (q ^ 2 / 2 * (smax m * ((t : ℝ) - s))) * (P A).toReal := by
  have hR := reg_of m P S hS
  obtain ⟨hi, he⟩ := mom_id m hS q s t hst A hA K hAK
  have hAm : MeasurableSet A := S.ℱ.le s A hA
  set R : Ω → ℝ := A.indicator fun ω => Real.exp (q * (S.M t ω - S.M s ω)
      - q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω)) with hRdef
  set F : Ω → ℝ := A.indicator fun ω => Real.exp (q * (S.M t ω - S.M s ω)) with hF
  have hq2 : 0 ≤ q ^ 2 / 2 := by positivity
  have hpt : ∀ ω, Real.exp (q ^ 2 / 2 * (smin m * ((t : ℝ) - s))) * R ω ≤ F ω ∧
      F ω ≤ Real.exp (q ^ 2 / 2 * (smax m * ((t : ℝ) - s))) * R ω := by
    intro ω
    obtain ⟨d1, d2⟩ := sig_diff m hR s t hst ω
    by_cases hω : ω ∈ A
    · rw [hRdef, hF, indicator_of_mem hω, indicator_of_mem hω, ← Real.exp_add, ← Real.exp_add]
      constructor
      · apply Real.exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_left d1 hq2]
      · apply Real.exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_left d2 hq2]
    · rw [hRdef, hF, indicator_of_notMem hω, indicator_of_notMem hω]; simp
  have hFm : Measurable F := by
    have := ((hR.Mmeas t).sub (hR.Mmeas s)).const_mul q
    exact (Real.measurable_exp.comp this).indicator hAm
  have hFi : Integrable F P := by
    refine (hi.const_mul (Real.exp (q ^ 2 / 2 * (smax m * ((t : ℝ) - s))))).mono'
      hFm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have hF0 : 0 ≤ F ω := by rw [hF]; exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) ω
    rw [Real.norm_eq_abs, abs_of_nonneg hF0]
    exact (hpt ω).2
  refine ⟨hFi, ?_, ?_⟩
  · rw [← he, ← integral_const_mul]
    exact integral_mono (hi.const_mul _) hFi fun ω => (hpt ω).1
  · rw [← he, ← integral_const_mul]
    exact integral_mono hFi (hi.const_mul _) fun ω => (hpt ω).2

end DIP1


section DIP2
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

/-- the exponent used in the anti-concentration bound -/
noncomputable def qa (β : ℝ) : ℝ := 2 * (β + 1) / smin m + 1

/-- the anti-concentration constant -/
noncomputable def cst (β : ℝ) : ℝ :=
  Real.exp (qa m β ^ 2 * smin m) / (4 * Real.exp (2 * qa m β ^ 2 * smax m))

lemma cst_pos (β : ℝ) : 0 < cst m β := by unfold cst; positivity

lemma qa_facts (hσ : ∀ j, 0 < m.σ j) (β : ℝ) (hβ : 0 ≤ β) :
    1 ≤ qa m β ∧ Real.exp (qa m β * β) ≤ Real.exp (qa m β ^ 2 / 2 * smin m) / 2 := by
  have hs := smin_pos m hσ
  have h1 : 0 ≤ 2 * (β + 1) / smin m := by positivity
  have hq1 : 1 ≤ qa m β := by unfold qa; linarith
  refine ⟨hq1, ?_⟩
  have key : qa m β * β + 1 ≤ qa m β ^ 2 / 2 * smin m := by
    have e : qa m β * smin m / 2 = (β + 1) + smin m / 2 := by
      unfold qa; field_simp
    have : qa m β ^ 2 / 2 * smin m = qa m β * (qa m β * smin m / 2) := by ring
    rw [this, e]
    nlinarith
  have h2 : Real.exp (qa m β * β) * 2 ≤ Real.exp (qa m β * β) * Real.exp 1 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
  rw [← Real.exp_add] at h2
  have h3 := Real.exp_le_exp.2 key
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- anti-concentration of a conditional increment of `M`, on sets where `M_s` is bounded -/
lemma anti_conc (hS : IsSetting m P S) (hσ : ∀ j, 0 < m.σ j) (β : ℝ) (hβ : 0 ≤ β)
    (s t : ℝ≥0) (hst : s < t) (A : Set Ω) (hA : MeasurableSet[S.ℱ s] A) (K : ℝ)
    (hAK : ∀ ω ∈ A, |S.M s ω| ≤ K) :
    cst m β * (P A).toReal ≤
      (P (A ∩ {ω | S.M t ω - S.M s ω < -(β * Real.sqrt ((t : ℝ) - s))})).toReal := by
  haveI := hS.1
  have hR := reg_of m P S hS
  have hAm : MeasurableSet A := S.ℱ.le s A hA
  have hst' : (s : ℝ) < t := hst
  set Δ : ℝ := (t : ℝ) - s with hΔ
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  have hsq : 0 < Real.sqrt Δ := Real.sqrt_pos.2 hΔ0
  set q := qa m β with hq
  obtain ⟨hq1, hqβ⟩ := qa_facts m hσ β hβ
  rw [← hq] at hq1 hqβ
  set Y : Ω → ℝ := fun ω => -(S.M t ω - S.M s ω) / Real.sqrt Δ with hY
  set Bset : Set Ω := {ω | S.M t ω - S.M s ω < -(β * Real.sqrt Δ)} with hBset
  have hYB : ∀ ω, ω ∈ Bset ↔ β < Y ω := by
    intro ω
    simp only [hBset, hY, mem_setOf_eq]
    rw [lt_div_iff₀ hsq]
    constructor <;> intro h <;> linarith
  have hBm : MeasurableSet Bset :=
    measurableSet_lt ((hR.Mmeas t).sub (hR.Mmeas s)) measurable_const
  -- exponential moments of `Y`
  have hq' : ∀ r : ℝ, (fun ω => Real.exp ((-(r / Real.sqrt Δ)) * (S.M t ω - S.M s ω))) =
      fun ω => Real.exp (r * Y ω) := by
    intro r; funext ω; simp only [hY]; congr 1; ring
  have hsqsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ0.le
  obtain ⟨hi1, hlo1, -⟩ := mom_bounds m hS (-(q / Real.sqrt Δ)) s t hst.le A hA K hAK
  obtain ⟨hi2, -, hup2⟩ := mom_bounds m hS (-((2 * q) / Real.sqrt Δ)) s t hst.le A hA K hAK
  rw [hq' q] at hi1 hlo1
  rw [hq' (2 * q)] at hi2 hup2
  have ex1 : (-(q / Real.sqrt Δ)) ^ 2 / 2 * (smin m * Δ) = q ^ 2 / 2 * smin m := by
    field_simp; rw [hsqsq]; ring
  have ex2 : (-((2 * q) / Real.sqrt Δ)) ^ 2 / 2 * (smax m * Δ) = 2 * q ^ 2 * smax m := by
    field_simp; rw [hsqsq]; ring
  rw [← hΔ, ex1] at hlo1
  rw [← hΔ, ex2] at hup2
  -- the pointwise splitting
  set D : ℝ := Real.exp (q ^ 2 / 2 * smin m) with hD
  set E : ℝ := Real.exp (2 * q ^ 2 * smax m) with hE
  have hD0 : 0 < D := Real.exp_pos _
  have hE0 : 0 < E := Real.exp_pos _
  set lam : ℝ := D / (2 * E) with hlam
  have hlam0 : 0 < lam := by positivity
  have hpt : ∀ ω, A.indicator (fun ω => Real.exp (q * Y ω)) ω ≤
      Real.exp (q * β) * A.indicator (fun _ => (1 : ℝ)) ω
        + lam / 2 * A.indicator (fun ω => Real.exp ((2 * q) * Y ω)) ω
        + 1 / (2 * lam) * (A ∩ Bset).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, indicator_of_mem hω, indicator_of_mem hω]
      have hpos : 0 ≤ lam / 2 * Real.exp ((2 * q) * Y ω) := by positivity
      by_cases hb : β < Y ω
      · rw [indicator_of_mem (show ω ∈ A ∩ Bset from ⟨hω, (hYB ω).2 hb⟩)]
        have amgm : Real.exp (q * Y ω) ≤ lam / 2 * Real.exp ((2 * q) * Y ω) + 1 / (2 * lam) := by
          have e2 : Real.exp ((2 * q) * Y ω) = Real.exp (q * Y ω) ^ 2 := by
            rw [sq, ← Real.exp_add]; ring_nf
          rw [e2]
          have hid : lam / 2 * Real.exp (q * Y ω) ^ 2 + 1 / (2 * lam) - Real.exp (q * Y ω) =
              (lam * Real.exp (q * Y ω) - 1) ^ 2 / (2 * lam) := by
            field_simp; ring
          have : 0 ≤ (lam * Real.exp (q * Y ω) - 1) ^ 2 / (2 * lam) := by positivity
          linarith
        have : 0 ≤ Real.exp (q * β) * 1 := by positivity
        linarith
      · rw [indicator_of_notMem (show ω ∉ A ∩ Bset from fun h => hb ((hYB ω).1 h.2))]
        have : Real.exp (q * Y ω) ≤ Real.exp (q * β) * 1 := by
          rw [mul_one]; apply Real.exp_le_exp.2
          exact mul_le_mul_of_nonneg_left (not_lt.1 hb) (by linarith)
        linarith
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, indicator_of_notMem hω,
        indicator_of_notMem (fun h : ω ∈ A ∩ Bset => hω h.1)]
      simp
  have hiA : Integrable (A.indicator fun _ => (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hAm
  have hiAB : Integrable ((A ∩ Bset).indicator fun _ => (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hAm.inter hBm)
  have hRi : Integrable (fun ω => Real.exp (q * β) * A.indicator (fun _ => (1 : ℝ)) ω
        + lam / 2 * A.indicator (fun ω => Real.exp ((2 * q) * Y ω)) ω
        + 1 / (2 * lam) * (A ∩ Bset).indicator (fun _ => (1 : ℝ)) ω) P :=
    ((hiA.const_mul _).add (hi2.const_mul _)).add (hiAB.const_mul _)
  have hint : ∫ ω, A.indicator (fun ω => Real.exp (q * Y ω)) ω ∂P ≤
      ∫ ω, (Real.exp (q * β) * A.indicator (fun _ => (1 : ℝ)) ω
        + lam / 2 * A.indicator (fun ω => Real.exp ((2 * q) * Y ω)) ω
        + 1 / (2 * lam) * (A ∩ Bset).indicator (fun _ => (1 : ℝ)) ω) ∂P :=
    integral_mono hi1 hRi hpt
  rw [integral_add (by exact ((hiA.const_mul _).add (hi2.const_mul _)))
      (by exact hiAB.const_mul _),
    integral_add (by exact hiA.const_mul _) (by exact hi2.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at hint
  have e1 : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂P = (P A).toReal := by
    rw [show (A.indicator fun _ => (1 : ℝ)) = A.indicator 1 from rfl, integral_indicator_one hAm]
    simp [Measure.real]
  have e2 : ∫ ω, (A ∩ Bset).indicator (fun _ => (1 : ℝ)) ω ∂P = (P (A ∩ Bset)).toReal := by
    rw [show ((A ∩ Bset).indicator fun _ => (1 : ℝ)) = (A ∩ Bset).indicator 1 from rfl,
      integral_indicator_one (hAm.inter hBm)]
    simp [Measure.real]
  rw [e1, e2] at hint
  set a := (P A).toReal with ha
  set p := (P (A ∩ Bset)).toReal with hp
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  -- combine
  have hβq : Real.exp (q * β) ≤ D / 2 := by rw [hD]; exact hqβ
  have h1 : D * a ≤ D / 2 * a + lam / 2 * (E * a) + 1 / (2 * lam) * p := by
    have := mul_le_mul_of_nonneg_right hβq ha0
    have h2 := mul_le_mul_of_nonneg_left hup2 (by positivity : (0 : ℝ) ≤ lam / 2)
    linarith
  have h3 : lam / 2 * (E * a) = D / 4 * a := by rw [hlam]; field_simp; ring
  rw [h3] at h1
  have h4 : D / 4 * a ≤ 1 / (2 * lam) * p := by linarith
  have h5 : 1 / (2 * lam) = E / D := by rw [hlam]; field_simp
  rw [h5] at h4
  have h6 : cst m β = D ^ 2 / (4 * E) := by
    unfold cst; rw [hD, hE, ← hq, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [h6]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * D)
  have e7 : 4 * D * (E / D * p) = 4 * E * p := by field_simp
  have e8 : 4 * D * (D / 4 * a) = D ^ 2 * a := by ring
  rw [e7, e8] at this
  linarith

/-- anti-concentration for an arbitrary set of `𝓕_s` -/
lemma anti_conc' (hS : IsSetting m P S) (hσ : ∀ j, 0 < m.σ j) (β : ℝ) (hβ : 0 ≤ β)
    (s t : ℝ≥0) (hst : s < t) (A : Set Ω) (hA : MeasurableSet[S.ℱ s] A) :
    ENNReal.ofReal (cst m β) * P A ≤
      P (A ∩ {ω | S.M t ω - S.M s ω < -(β * Real.sqrt ((t : ℝ) - s))}) := by
  haveI := hS.1
  have hR := reg_of m P S hS
  set Bset : Set Ω := {ω | S.M t ω - S.M s ω < -(β * Real.sqrt ((t : ℝ) - s))} with hBset
  set AK : ℕ → Set Ω := fun K => A ∩ (fun ω => |S.M s ω|) ⁻¹' Iic (K : ℝ) with hAK
  have hMs : Measurable[S.ℱ s] (S.M s) := by
    -- `M_s` is recovered from the exponential martingale with `q = 1`
    have h1 := ((EE_mart m hS 1).1 s).measurable
    have h2 : Measurable[S.ℱ s] fun ω => sigSqInt m S s ω := by
      have := @intStop_meas Ω (S.ℱ s) S.ε s
        (fun u hu => (hR.adapt u).mono (S.ℱ.mono hu) le_rfl) hR.rc (fun j => m.σ j ^ 2)
      unfold sigSqInt
      exact this
    have : S.M s = fun ω => Real.log (EE m S 1 s ω) + 1 / 2 * sigSqInt m S s ω := by
      funext ω; unfold EE; rw [Real.log_exp]; ring
    rw [this]
    exact (Real.measurable_log.comp h1).add (h2.const_mul _)
  have hAKm : ∀ K : ℕ, MeasurableSet[S.ℱ s] (AK K) := fun K =>
    hA.inter ((measurable_abs.comp hMs) measurableSet_Iic)
  have hle : ∀ K : ℕ, ENNReal.ofReal (cst m β) * P (AK K) ≤ P (A ∩ Bset) := by
    intro K
    have h := anti_conc m hS hσ β hβ s t hst (AK K) (hAKm K) K (fun ω hω => hω.2)
    calc ENNReal.ofReal (cst m β) * P (AK K)
        = ENNReal.ofReal (cst m β * (P (AK K)).toReal) := by
          rw [ENNReal.ofReal_mul (cst_pos m β).le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal ((P (AK K ∩ Bset)).toReal) := ENNReal.ofReal_le_ofReal h
      _ = P (AK K ∩ Bset) := ENNReal.ofReal_toReal (measure_ne_top _ _)
      _ ≤ P (A ∩ Bset) := measure_mono (inter_subset_inter_left _ inter_subset_left)
  have hmono : Monotone AK := by
    intro K L hKL ω hω
    exact ⟨hω.1, show |S.M s ω| ≤ (L : ℝ) from le_trans hω.2 (Nat.cast_le.2 hKL)⟩
  have hU : (⋃ K, AK K) = A := by
    ext ω
    simp only [mem_iUnion, hAK, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨K, h, -⟩; exact h
    · intro h
      obtain ⟨K, hK⟩ := exists_nat_ge (|S.M s ω|)
      exact ⟨K, h, hK⟩
  have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU] at ht
  have ht2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (cst m β)) ht (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto ht2 (Eventually.of_forall hle)

end DIP2


section DIP3
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

/-- `M_s` is `𝓕_s`-measurable -/
lemma M_adapt (hS : IsSetting m P S) (s : ℝ≥0) : Measurable[S.ℱ s] (S.M s) := by
  have hR := reg_of m P S hS
  have h1 := ((EE_mart m hS 1).1 s).measurable
  have h2 : Measurable[S.ℱ s] fun ω => sigSqInt m S s ω := by
    have := @intStop_meas Ω (S.ℱ s) S.ε s
      (fun u hu => (hR.adapt u).mono (S.ℱ.mono hu) le_rfl) hR.rc (fun j => m.σ j ^ 2)
    unfold sigSqInt
    exact this
  have : S.M s = fun ω => Real.log (EE m S 1 s ω) + 1 / 2 * sigSqInt m S s ω := by
    funext ω; unfold EE; rw [Real.log_exp]; ring
  rw [this]
  exact (Real.measurable_log.comp h1).add (h2.const_mul _)

lemma M_zero (hS : IsSetting m P S) (ω : Ω) : S.M 0 ω = 0 := hS.2.2.2.2.2.2.2.2.2 ω

/-- exponential (Chernoff) tail bound for `M_s` -/
lemma tail_bd (hS : IsSetting m P S) (q a : ℝ) (s : ℝ≥0) :
    P.real {ω | a ≤ q * S.M s ω} ≤ Real.exp (-a + q ^ 2 / 2 * (smax m * s)) := by
  haveI := hS.1
  obtain ⟨hi, -, hup⟩ := mom_bounds m hS q 0 s (by simp) univ MeasurableSet.univ 0
    (by intro ω _; simp [M_zero m hS ω])
  simp only [indicator_univ, M_zero m hS, sub_zero, measure_univ, ENNReal.toReal_one, mul_one,
    NNReal.coe_zero] at hi hup
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Eventually.of_forall (fun ω => (Real.exp_pos (q * S.M s ω)).le)) hi (Real.exp a)
  have hsub : {ω | a ≤ q * S.M s ω} ⊆ {x | Real.exp a ≤ Real.exp (q * S.M s x)} := by
    intro ω hω; exact Real.exp_le_exp.2 hω
  have hmono : P.real {ω | a ≤ q * S.M s ω} ≤ P.real {x | Real.exp a ≤ Real.exp (q * S.M s x)} :=
    measureReal_mono hsub
  have hfin : Real.exp a * P.real {ω | a ≤ q * S.M s ω} ≤
      Real.exp (q ^ 2 / 2 * (smax m * s)) := by
    have := mul_le_mul_of_nonneg_left hmono (Real.exp_pos a).le
    linarith
  rw [Real.exp_add, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos a)]
  exact hfin

/-- two-sided tail bound at the scale `√(R s)` -/
lemma tail_abs (hS : IsSetting m P S) (s : ℝ≥0) (hs : 0 < (s : ℝ)) (R : ℝ) (hR : 0 ≤ R) :
    P.real {ω | 1 / 2 * Real.sqrt (R * s) ≤ |S.M s ω|} ≤
      2 * Real.exp (smax m / 2 - Real.sqrt R / 2) := by
  haveI := hS.1
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  set q : ℝ := (Real.sqrt s)⁻¹ with hq
  have hq2 : q ^ 2 / 2 * (smax m * s) = smax m / 2 := by
    rw [hq, inv_pow, Real.sq_sqrt hs.le]; field_simp
  have hsub : {ω | 1 / 2 * Real.sqrt (R * s) ≤ |S.M s ω|} ⊆
      {ω | Real.sqrt R / 2 ≤ q * S.M s ω} ∪ {ω | Real.sqrt R / 2 ≤ (-q) * S.M s ω} := by
    intro ω hω
    simp only [mem_setOf_eq] at hω
    rw [Real.sqrt_mul hR] at hω
    rcases le_abs'.1 hω with h | h
    · right
      show Real.sqrt R / 2 ≤ -q * S.M s ω
      rw [hq, neg_mul, inv_mul_eq_div, ← neg_div, le_div_iff₀ hss]; linarith
    · left
      show Real.sqrt R / 2 ≤ q * S.M s ω
      rw [hq, inv_mul_eq_div, le_div_iff₀ hss]; linarith
  have h1 := tail_bd m hS q (Real.sqrt R / 2) s
  have h2 := tail_bd m hS (-q) (Real.sqrt R / 2) s
  rw [hq2] at h1
  rw [neg_sq, hq2] at h2
  calc P.real {ω | 1 / 2 * Real.sqrt (R * s) ≤ |S.M s ω|}
      ≤ P.real ({ω | Real.sqrt R / 2 ≤ q * S.M s ω} ∪
          {ω | Real.sqrt R / 2 ≤ (-q) * S.M s ω}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (smax m / 2 - Real.sqrt R / 2) := by
      have e : -(Real.sqrt R / 2) + smax m / 2 = smax m / 2 - Real.sqrt R / 2 := by ring
      rw [e] at h1 h2; linarith

lemma cst_le_one (β : ℝ) : cst m β ≤ 1 := by
  unfold cst
  rw [div_le_one (by positivity)]
  have hq : 0 ≤ qa m β ^ 2 := sq_nonneg _
  have : qa m β ^ 2 * smin m ≤ 2 * qa m β ^ 2 * smax m := by
    have h1 := smin_le_smax m
    have h2 := smax_nonneg m
    nlinarith
  have h3 := Real.exp_le_exp.2 this
  have h4 := Real.exp_pos (2 * qa m β ^ 2 * smax m)
  linarith

/-- one window step: the event "no dip on `[s,t]`" keeps at most a fraction `1 − c` -/
lemma window_step (hS : IsSetting m P S) (hσ : ∀ j, 0 < m.σ j)
    (s t : ℝ≥0) (hst : s < t) (A : Set Ω) (hA : MeasurableSet[S.ℱ s] A) :
    MeasurableSet[S.ℱ t] (A ∩ {ω | -(2 * Real.sqrt ((t : ℝ) - s)) ≤ S.M t ω - S.M s ω}) ∧
    P.real (A ∩ {ω | -(2 * Real.sqrt ((t : ℝ) - s)) ≤ S.M t ω - S.M s ω}) ≤
      (1 - cst m 2) * P.real A := by
  haveI := hS.1
  have hf : Measurable[S.ℱ t] fun ω => S.M t ω - S.M s ω :=
    (M_adapt m hS t).sub ((M_adapt m hS s).mono (S.ℱ.mono hst.le) le_rfl)
  have hC : MeasurableSet[S.ℱ t] {ω | -(2 * Real.sqrt ((t : ℝ) - s)) ≤ S.M t ω - S.M s ω} :=
    hf measurableSet_Ici
  refine ⟨(S.ℱ.mono hst.le A hA).inter hC, ?_⟩
  have h := anti_conc' m hS hσ 2 (by norm_num) s t hst A hA
  have hAm : MeasurableSet A := S.ℱ.le s A hA
  set B : Set Ω := {ω | S.M t ω - S.M s ω < -(2 * Real.sqrt ((t : ℝ) - s))} with hB
  have hBm : MeasurableSet B := by
    have : Measurable fun ω => S.M t ω - S.M s ω := hf.mono (S.ℱ.le t) le_rfl
    exact this measurableSet_Iio
  have hr : cst m 2 * P.real A ≤ P.real (A ∩ B) := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (cst_pos m 2).le] at this
  have hc : {ω | -(2 * Real.sqrt ((t : ℝ) - s)) ≤ S.M t ω - S.M s ω} = Bᶜ := by
    ext ω; simp [hB, not_lt]
  rw [hc, ← diff_eq]
  have hsum := measureReal_inter_add_sdiff (μ := P) (s := A) hBm
  linarith

/-- iterated window bound along an increasing sequence of times -/
lemma window_iter (hS : IsSetting m P S) (hσ : ∀ j, 0 < m.σ j) (τ : ℕ → ℝ≥0)
    (hτ : StrictMono τ) (L : ℕ) :
    MeasurableSet[S.ℱ (τ L)] {ω | ∀ j < L, -(2 * Real.sqrt ((τ (j + 1) : ℝ) - τ j)) ≤
        S.M (τ (j + 1)) ω - S.M (τ j) ω} ∧
    P.real {ω | ∀ j < L, -(2 * Real.sqrt ((τ (j + 1) : ℝ) - τ j)) ≤
        S.M (τ (j + 1)) ω - S.M (τ j) ω} ≤ (1 - cst m 2) ^ L := by
  haveI := hS.1
  induction L with
  | zero =>
    simp only [not_lt_zero, IsEmpty.forall_iff, implies_true, setOf_true, pow_zero]
    exact ⟨MeasurableSet.univ, by simp⟩
  | succ L ih =>
    have heq : {ω | ∀ j < L + 1, -(2 * Real.sqrt ((τ (j + 1) : ℝ) - τ j)) ≤
        S.M (τ (j + 1)) ω - S.M (τ j) ω} =
        {ω | ∀ j < L, -(2 * Real.sqrt ((τ (j + 1) : ℝ) - τ j)) ≤
          S.M (τ (j + 1)) ω - S.M (τ j) ω} ∩
        {ω | -(2 * Real.sqrt ((τ (L + 1) : ℝ) - τ L)) ≤ S.M (τ (L + 1)) ω - S.M (τ L) ω} := by
      ext ω
      simp only [mem_setOf_eq, mem_inter_iff]
      constructor
      · intro h; exact ⟨fun j hj => h j (by omega), h L (by omega)⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
        · exact h1 j h
        · subst h; exact h2
    rw [heq]
    obtain ⟨hm, hp⟩ := window_step m hS hσ (τ L) (τ (L + 1)) (hτ (Nat.lt_succ_self L)) _ ih.1
    refine ⟨hm, hp.trans ?_⟩
    have hc0 : 0 ≤ 1 - cst m 2 := by linarith [cst_le_one m 2]
    have := mul_le_mul_of_nonneg_left ih.2 hc0
    rw [pow_succ]; linarith

end DIP3


section HIT
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

/-- `X̄_t` is `𝓕_t`-measurable -/
lemma Xbar_adapt (hS : IsSetting m P S) (x : ℝ) (t : ℝ≥0) : Measurable[S.ℱ t] (Xbar m S x t) := by
  have hR := reg_of m P S hS
  have h2 : Measurable[S.ℱ t] fun ω => sigSqInt m S t ω := by
    have := @intStop_meas Ω (S.ℱ t) S.ε t
      (fun u hu => (hR.adapt u).mono (S.ℱ.mono hu) le_rfl) hR.rc (fun j => m.σ j ^ 2)
    unfold sigSqInt; exact this
  have h3 := M_adapt m hS t
  have : Xbar m S x t = fun ω => x * Real.exp (-(m.δ * t) + sigSqInt m S t ω / 2 + S.M t ω) := by
    funext ω; rfl
  rw [this]
  exact measurable_const.mul
    (Real.measurable_exp.comp ((measurable_const.add (h2.div_const _)).add h3))

/-- the hitting time is attained from the right: `τ ≤ t` iff the stopping set is met before `t` -/
lemma hit_le_iff (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (t : ℝ≥0) :
    hitTime m S a x ω ≤ t ↔ ∃ s : ℝ≥0, s ≤ t ∧ Xbar m S x s ω ≤ a (S.ε s ω) := by
  constructor
  · intro hle
    by_contra hno
    push_neg at hno
    have ht := hno t le_rfl
    obtain ⟨h, hh, hc⟩ := hR.rc ω t
    have hev : ∀ᶠ s in 𝓝 t, a (S.ε t ω) < Xbar m S x s ω :=
      (Xbar_cont m hR x ω).continuousAt.eventually (lt_mem_nhds ht)
    obtain ⟨u, htu, hu⟩ := exists_Ico_subset_of_mem_nhds hev ⟨t + 1, by simp⟩
    have hth : t < t + h := by simpa using hh
    have hv : t < min u (t + h) := lt_min htu hth
    have hge : ((min u (t + h) : ℝ≥0) : WithTop ℝ≥0) ≤ hitTime m S a x ω := by
      unfold hitTime
      refine le_iInf₂ fun s hs => ?_
      simp only [mem_setOf_eq] at hs
      rw [WithTop.coe_le_coe]
      by_contra hlt
      push_neg at hlt
      by_cases hst : s ≤ t
      · exact absurd hs (not_le.2 (hno s hst))
      · push_neg at hst
        have h1 : s ∈ Ico t u := ⟨hst.le, lt_of_lt_of_le hlt (min_le_left _ _)⟩
        have h2 : a (S.ε t ω) < Xbar m S x s ω := hu h1
        have h3 : S.ε s ω = S.ε t ω := hc s hst.le (lt_of_lt_of_le hlt (min_le_right _ _))
        rw [h3] at hs
        linarith
    have := hge.trans hle
    rw [WithTop.coe_le_coe] at this
    exact absurd this (not_le.2 hv)
  · rintro ⟨s, hst, hs⟩
    unfold hitTime
    exact (iInf₂_le s hs).trans (WithTop.coe_le_coe.2 hst)

/-- countable grid of times in `[0,t]`: the rationals below `t` together with `t` -/
noncomputable def pt (t : ℝ≥0) : Option ℚ → ℝ≥0 := fun o => o.elim t (fun q => min t (Real.toNNReal q))

lemma pt_le (t : ℝ≥0) (o : Option ℚ) : pt t o ≤ t := by
  cases o with
  | none => exact le_rfl
  | some q => exact min_le_left _ _

lemma pt_none (t : ℝ≥0) : pt t none = t := rfl

lemma pt_some (t : ℝ≥0) (q : ℚ) (hq0 : 0 ≤ (q : ℝ)) (hqt : (q : ℝ) ≤ t) :
    (pt t (some q) : ℝ) = q := by
  show ((min t (Real.toNNReal q) : ℝ≥0) : ℝ) = q
  rw [NNReal.coe_min, Real.coe_toNNReal _ hq0, min_eq_right hqt]

/-- a countable description of "the stopping set is met before `t`" -/
lemma exists_hit_iff (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (t : ℝ≥0) :
    (∃ s : ℝ≥0, s ≤ t ∧ Xbar m S x s ω ≤ a (S.ε s ω)) ↔
    ∃ j : Fin 2, ∃ k : ℕ, ∀ n : ℕ, ∃ o : Option ℚ,
      (∀ o' : Option ℚ, pt t o ≤ pt t o' → (pt t o' : ℝ) ≤ pt t o + 1 / ((k : ℝ) + 1) →
        S.ε (pt t o') ω = j) ∧
      Xbar m S x (pt t o) ω < a j + 1 / ((n : ℝ) + 1) := by
  constructor
  · rintro ⟨s, hst, hs⟩
    rcases hst.lt_or_eq with hlt | heq
    · obtain ⟨h, hh, hc⟩ := hR.rc ω s
      have hh' : (0 : ℝ) < (h : ℝ) / 2 := by positivity
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hh'
      refine ⟨S.ε s ω, k, fun n => ?_⟩
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hev : ∀ᶠ r in 𝓝 s, Xbar m S x r ω < a (S.ε s ω) + 1 / ((n : ℝ) + 1) :=
        (Xbar_cont m hR x ω).continuousAt.eventually (gt_mem_nhds (by linarith))
      obtain ⟨u, hsu, hu⟩ := exists_Ico_subset_of_mem_nhds hev ⟨t, hlt⟩
      have hsu' : (s : ℝ) < u := hsu
      have hlt' : (s : ℝ) < t := hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (show (s : ℝ) < min (min (u : ℝ) t) ((s : ℝ) + h / 2) from
          lt_min (lt_min hsu' hlt') (by linarith))
      have hs0 : (0 : ℝ) ≤ s := s.2
      have hqu : (q : ℝ) < u := lt_of_lt_of_le hq2 ((min_le_left _ _).trans (min_le_left _ _))
      have hqt : (q : ℝ) < t := lt_of_lt_of_le hq2 ((min_le_left _ _).trans (min_le_right _ _))
      have hqh : (q : ℝ) < s + h / 2 := lt_of_lt_of_le hq2 (min_le_right _ _)
      have hpq := pt_some t q (by linarith) hqt.le
      refine ⟨some q, ?_, ?_⟩
      · intro o' h1 h2
        have h1' : (q : ℝ) ≤ pt t o' := by rw [← hpq]; exact_mod_cast h1
        rw [hpq] at h2
        apply hc
        · rw [← NNReal.coe_le_coe]; linarith
        · rw [← NNReal.coe_lt_coe]; push_cast; linarith
      · apply hu
        constructor
        · rw [← NNReal.coe_le_coe, hpq]; linarith
        · rw [← NNReal.coe_lt_coe, hpq]; exact hqu
    · subst heq
      refine ⟨S.ε s ω, 0, fun n => ⟨none, ?_, ?_⟩⟩
      · intro o' h1 _
        rw [pt_none] at h1
        have := le_antisymm (pt_le s o') h1
        rw [this]
      · rw [pt_none]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
  · rintro ⟨j, k, hall⟩
    choose o ho using hall
    have hmem : ∀ n, pt t (o n) ∈ Icc (0 : ℝ≥0) t := fun n => ⟨by simp, pt_le t (o n)⟩
    obtain ⟨s, hs, φ, hφ, hlim⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).tendsto_subseq hmem
    have hlimR : Tendsto (fun n => (pt t (o (φ n)) : ℝ)) atTop (𝓝 (s : ℝ)) :=
      (NNReal.continuous_coe.tendsto s).comp hlim
    have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    set δ : ℝ := 1 / ((k : ℝ) + 1) with hδdef
    -- the regime at the limit point
    have hεs : S.ε s ω = j := by
      rcases hs.2.lt_or_eq with hlt | heq
      · obtain ⟨h, hh, hc⟩ := hR.rc ω s
        have hh0 : (0 : ℝ) < h := hh
        have hlt' : (s : ℝ) < t := hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
          (show (s : ℝ) < min (min ((s : ℝ) + h) t) ((s : ℝ) + δ / 2) from
            lt_min (lt_min (by linarith) hlt') (by linarith))
        have hs0 : (0 : ℝ) ≤ s := s.2
        have hqh : (q : ℝ) < s + h := lt_of_lt_of_le hq2 ((min_le_left _ _).trans (min_le_left _ _))
        have hqt : (q : ℝ) < t := lt_of_lt_of_le hq2 ((min_le_left _ _).trans (min_le_right _ _))
        have hqδ : (q : ℝ) < s + δ / 2 := lt_of_lt_of_le hq2 (min_le_right _ _)
        have hpq := pt_some t q (by linarith) hqt.le
        have hev1 := (tendsto_order.1 hlimR).1 ((s : ℝ) - δ / 2) (by linarith)
        have hev2 := (tendsto_order.1 hlimR).2 (q : ℝ) hq1
        obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
        have hW := (ho (φ n)).1 (some q)
          (by rw [← NNReal.coe_le_coe, hpq]; exact hn2.le) (by rw [hpq]; linarith)
        have hc' := hc (pt t (some q)) (by rw [← NNReal.coe_le_coe, hpq]; linarith)
          (by rw [← NNReal.coe_lt_coe]; push_cast; rw [hpq]; exact hqh)
        rw [← hc', hW]
      · have hev1 := (tendsto_order.1 hlimR).1 ((s : ℝ) - δ) (by linarith)
        obtain ⟨n, hn⟩ := hev1.exists
        have hW := (ho (φ n)).1 none (by rw [pt_none]; exact pt_le t _)
          (by rw [pt_none]; have : (s : ℝ) = t := congrArg _ heq; linarith)
        rw [pt_none] at hW
        rw [heq]; exact hW
    refine ⟨s, hs.2, ?_⟩
    rw [hεs]
    have hX : Tendsto (fun n => Xbar m S x (pt t (o (φ n))) ω) atTop (𝓝 (Xbar m S x s ω)) :=
      ((Xbar_cont m hR x ω).tendsto s).comp hlim
    have hB : Tendsto (fun n : ℕ => a j + 1 / ((n : ℝ) + 1)) atTop (𝓝 (a j + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hB
    refine le_of_tendsto_of_tendsto' hX hB fun n => ?_
    have h1 := (ho (φ n)).2
    have h2 : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
    have h3 : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith

/-- the hitting time `τ⋆` of the stopping region is an `𝔽`-stopping time -/
theorem hit_stopping (hS : IsSetting m P S) (a : Fin 2 → ℝ) (x : ℝ) :
    IsStoppingTime S.ℱ (hitTime m S a x) := by
  intro t
  have hR := reg_of m P S hS
  have hset : {ω | hitTime m S a x ω ≤ t} = ⋃ j : Fin 2, ⋃ k : ℕ, ⋂ n : ℕ, ⋃ o : Option ℚ,
      ((⋂ o' : Option ℚ, {ω | pt t o ≤ pt t o' → (pt t o' : ℝ) ≤ pt t o + 1 / ((k : ℝ) + 1) →
        S.ε (pt t o') ω = j}) ∩
      {ω | Xbar m S x (pt t o) ω < a j + 1 / ((n : ℝ) + 1)}) := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter, mem_inter_iff]
    rw [hit_le_iff m hR a x ω t, exists_hit_iff m hR a x ω t]
  rw [hset]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun o => MeasurableSet.inter (MeasurableSet.iInter fun o' => ?_) ?_
  · by_cases hc : pt t o ≤ pt t o' ∧ (pt t o' : ℝ) ≤ pt t o + 1 / ((k : ℝ) + 1)
    · have : {ω | pt t o ≤ pt t o' → (pt t o' : ℝ) ≤ pt t o + 1 / ((k : ℝ) + 1) →
          S.ε (pt t o') ω = j} = S.ε (pt t o') ⁻¹' {j} := by
        ext ω; simp only [mem_setOf_eq, mem_preimage, mem_singleton_iff, hc.1, hc.2, true_implies]
      rw [this]
      exact ((hR.adapt _).mono (S.ℱ.mono (pt_le t o')) le_rfl) (measurableSet_singleton j)
    · have : {ω | pt t o ≤ pt t o' → (pt t o' : ℝ) ≤ pt t o + 1 / ((k : ℝ) + 1) →
          S.ε (pt t o') ω = j} = univ := by
        ext ω
        simp only [mem_setOf_eq, mem_univ, iff_true]
        intro h1 h2
        exact absurd ⟨h1, h2⟩ hc
      rw [this]; exact MeasurableSet.univ
  · exact ((Xbar_adapt m hS x _).mono (S.ℱ.mono (pt_le t o)) le_rfl) measurableSet_Iio

end HIT

end MFIrrevDYN

open MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (a : Fin 2 → ℝ) (x : ℝ) :
    IsStoppingTime S.ℱ (hitTime m S a x) :=
  MFIrrevDYN.hit_stopping m hS a x
