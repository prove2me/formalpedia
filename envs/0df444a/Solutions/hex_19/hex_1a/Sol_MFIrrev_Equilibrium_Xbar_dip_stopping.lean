-- Prove2me | solution 1 for MFIrrev.Equilibrium.Xbar_dip_stopping
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:06:59.474094+00:00
-- url     : https://prove2.me/submissions/edd312d9-a54c-4df7-890d-e6cc12de7b5f

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_7c.hex_70.Thm_MFIrrev_Equilibrium_Xbar_strong_markov_dyadic
import Theorems.hex_b4.hex_f5.Thm_MFIrrev_Equilibrium_Xbar_immediate_dip

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevDST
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

end Growth

/-! ## Immediate dip after a stopping time -/

/-- dyadic ceiling of a time -/
noncomputable def cup (p : ℕ) (s : ℝ≥0) : ℝ≥0 := ((⌈(s : ℝ) * 2 ^ p⌉₊ : ℕ) : ℝ≥0) / 2 ^ p

/-- dyadic floor of a time -/
noncomputable def flo (p : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌊(t : ℝ) * 2 ^ p⌋₊ : ℕ) : ℝ≥0) / 2 ^ p

lemma cup_coe (p : ℕ) (s : ℝ≥0) : (cup p s : ℝ) = (⌈(s : ℝ) * 2 ^ p⌉₊ : ℝ) / 2 ^ p := by
  unfold cup; push_cast; rfl

lemma cup_ge (p : ℕ) (s : ℝ≥0) : s ≤ cup p s := by
  rw [← NNReal.coe_le_coe, cup_coe, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

lemma cup_lt (p : ℕ) (s : ℝ≥0) : (cup p s : ℝ) < s + 1 / 2 ^ p := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  rw [cup_coe, div_lt_iff₀ h2, add_mul, one_div, inv_mul_cancel₀ h2.ne']
  exact Nat.ceil_lt_add_one (by positivity)

lemma flo_le (p : ℕ) (t : ℝ≥0) : flo p t ≤ t := by
  rw [← NNReal.coe_le_coe]
  unfold flo
  push_cast
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma cup_le_iff (p : ℕ) (s t : ℝ≥0) : cup p s ≤ t ↔ s ≤ flo p t := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, cup_coe]
  unfold flo
  push_cast
  rw [div_le_iff₀ h2, le_div_iff₀ h2, ← Nat.le_floor_iff (by positivity), Nat.ceil_le]

/-- dyadic upper approximation of a random time -/
noncomputable def upT (p : ℕ) (T : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 := (T ω).map (cup p)

lemma upT_stop {S : Setting Ω} (p : ℕ) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime S.ℱ T) :
    IsStoppingTime S.ℱ (upT p T) := by
  intro t
  have he : {ω | upT p T ω ≤ (t : WithTop ℝ≥0)} = {ω | T ω ≤ ((flo p t : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    unfold upT
    cases T ω with
    | top => rw [WithTop.map_top]; exact iff_of_false (WithTop.not_top_le_coe _) (WithTop.not_top_le_coe _)
    | coe s => rw [WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_le_coe, cup_le_iff]
  rw [he]
  exact S.ℱ.mono (flo_le p t) _ (hT _)

lemma upT_dyadic (p : ℕ) (T : Ω → WithTop ℝ≥0) (ω : Ω) (s : ℝ≥0) (h : upT p T ω = s) :
    ∃ k : ℕ, s = (k : ℝ≥0) / 2 ^ p := by
  unfold upT at h
  cases hT : T ω with
  | top => rw [hT, WithTop.map_top] at h; exact absurd h.symm WithTop.coe_ne_top
  | coe u =>
    rw [hT, WithTop.map_coe] at h
    exact ⟨_, (WithTop.coe_inj.mp h).symm⟩

lemma upT_ne_top (p : ℕ) (T : Ω → WithTop ℝ≥0) (ω : Ω) : upT p T ω ≠ ⊤ ↔ T ω ≠ ⊤ := by
  unfold upT
  cases T ω with
  | top => rw [WithTop.map_top]
  | coe s => rw [WithTop.map_coe]; exact iff_of_true WithTop.coe_ne_top WithTop.coe_ne_top

lemma upT_untop (p : ℕ) (T : Ω → WithTop ℝ≥0) (ω : Ω) (h : T ω ≠ ⊤) :
    (upT p T ω).untopD 0 = cup p ((T ω).untopD 0) := by
  unfold upT
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp h
  rw [← hs, WithTop.map_coe, WithTop.untopD_coe, WithTop.untopD_coe]

section DipMain
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma Xbar_zero (hS : IsSetting m P S) (y : ℝ) (ω : Ω) : Xbar m S y 0 ω = y := by
  have hM : S.M 0 ω = 0 := hS.2.2.2.2.2.2.2.2.2 ω
  simp [Xbar, sigSqInt, hM]

lemma Xbar_scale (y : ℝ) (t : ℝ≥0) (ω : Ω) : Xbar m S y t ω = y * Xbar m S 1 t ω := by
  simp [Xbar]

/-- the path set "no dip of relative size `d` within `η`", tested at rational times -/
def Gd (η : ℝ≥0) (d : ℝ) : Set (ℝ≥0 → ℝ) :=
  {w | ∀ q : ℚ, (q : ℝ).toNNReal ≤ η → Real.exp (-d) * w 0 ≤ w (q : ℝ).toNNReal}

lemma Gd_meas (η : ℝ≥0) (d : ℝ) : MeasurableSet (Gd η d) := by
  have : Gd η d = ⋂ q : ℚ, {w : ℝ≥0 → ℝ | (q : ℝ).toNNReal ≤ η →
      Real.exp (-d) * w 0 ≤ w (q : ℝ).toNNReal} := by
    ext w; simp [Gd]
  rw [this]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ).toNNReal ≤ η
  · simp only [hq, true_implies]
    exact measurableSet_le (measurable_const.mul (measurable_pi_apply 0)) (measurable_pi_apply _)
  · simp [hq]

/-- the corresponding event for `X̄¹` -/
def G1 (η : ℝ≥0) (d : ℝ) : Set Ω :=
  {ω | ∀ q : ℚ, (q : ℝ).toNNReal ≤ η → Real.exp (-d) ≤ Xbar m S 1 (q : ℝ).toNNReal ω}

lemma G1_meas (hR : Reg S) (η : ℝ≥0) (d : ℝ) : MeasurableSet (G1 m (S := S) η d) := by
  have : G1 m (S := S) η d = ⋂ q : ℚ, {ω : Ω | (q : ℝ).toNNReal ≤ η →
      Real.exp (-d) ≤ Xbar m S 1 (q : ℝ).toNNReal ω} := by
    ext w; simp [G1]
  rw [this]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ).toNNReal ≤ η
  · simp only [hq, true_implies]
    exact measurableSet_le measurable_const
      ((Xbar_meas m hR 1).comp (measurable_const.prodMk measurable_id))
  · simp [hq]

lemma path_mem_Gd (hS : IsSetting m P S) (η : ℝ≥0) (d : ℝ) (y : ℝ) (hy : 0 < y) (ω : Ω) :
    (fun r => Xbar m S y r ω) ∈ Gd η d ↔ ω ∈ G1 m (S := S) η d := by
  simp only [Gd, G1, mem_setOf_eq, Xbar_zero m hS]
  refine forall_congr' fun q => imp_congr_right fun _ => ?_
  rw [Xbar_scale m y, mul_comm (Real.exp _) y]
  exact mul_le_mul_iff_right₀ hy

/-- one dyadic level: the "no dip" event after `upT p T` has probability at most `Σ_j P_j(G1)`. -/
lemma dip_level (hS : IsSetting m P S) (x : ℝ) (hx : 0 < x) (T : Ω → WithTop ℝ≥0)
    (hT : IsStoppingTime S.ℱ T) (η : ℝ≥0) (d : ℝ) (p : ℕ) :
    P {ω | upT p T ω ≠ ⊤ ∧
        (fun r => Xbar m S x ((upT p T ω).untopD 0 + r) ω) ∈ Gd η d} ≤
      ∑ j : Fin 2, Pcond P S j (G1 m (S := S) η d) := by
  haveI := hS.1
  have hR := reg_of m P S hS
  have hU := upT_stop p hT
  have hUm : Measurable fun ω => (upT p T ω).untopD 0 := hU.measurable'.untopD 0
  set path : Ω → ℝ≥0 → ℝ := fun ω r => Xbar m S x ((upT p T ω).untopD 0 + r) ω with hpath
  have hpm : Measurable path := measurable_pi_lambda _ fun r =>
    (Xbar_meas m hR x).comp ((hUm.add_const r).prodMk measurable_id)
  have hB : MeasurableSet (path ⁻¹' Gd η d) := (Gd_meas η d).preimage hpm
  set Φ : Unit → (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞ :=
    fun _ w _ => (Gd η d).indicator (fun _ => (1 : ℝ≥0∞)) w with hΦ
  have hΦm : Measurable fun q : Unit × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => Φ q.1 q.2.1 q.2.2 :=
    (measurable_const.indicator (Gd_meas η d)).comp (measurable_fst.comp measurable_snd)
  have hSM := Xbar_strong_markov_dyadic m P S hS p x (upT p T) hU (upT_dyadic p T)
    (fun _ => ()) measurable_const Φ hΦm
  have hL : P {ω | upT p T ω ≠ ⊤ ∧ path ω ∈ Gd η d} =
      ∫⁻ ω in {ω | upT p T ω ≠ ⊤}, Φ () (path ω) (fun r => S.ε ((upT p T ω).untopD 0 + r) ω) ∂P := by
    have : (fun ω => Φ () (path ω) (fun r => S.ε ((upT p T ω).untopD 0 + r) ω)) =
        (path ⁻¹' Gd η d).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ω
      simp only [hΦ]
      by_cases h : path ω ∈ Gd η d
      · rw [indicator_of_mem h, indicator_of_mem (show ω ∈ path ⁻¹' Gd η d from h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show ω ∉ path ⁻¹' Gd η d from h)]
    rw [this, lintegral_indicator_const hB, one_mul, Measure.restrict_apply hB]
    congr 1
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
    exact and_comm
  rw [hL, hSM]
  refine Finset.sum_le_sum fun j _ => ?_
  have hin : ∀ ω, ∫⁻ ω', Φ () (fun r => Xbar m S (Xbar m S x ((upT p T ω).untopD 0) ω) r ω')
      (fun r => S.ε r ω') ∂(Pcond P S j) = Pcond P S j (G1 m (S := S) η d) := by
    intro ω
    have hy : 0 < Xbar m S x ((upT p T ω).untopD 0) ω := by unfold Xbar; positivity
    have : (fun ω' => Φ () (fun r => Xbar m S (Xbar m S x ((upT p T ω).untopD 0) ω) r ω')
        (fun r => S.ε r ω')) = (G1 m (S := S) η d).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ω'
      simp only [hΦ]
      by_cases h : ω' ∈ G1 m (S := S) η d
      · rw [indicator_of_mem h, indicator_of_mem ((path_mem_Gd m hS η d _ hy ω').2 h)]
      · rw [indicator_of_notMem h,
          indicator_of_notMem (fun h' => h ((path_mem_Gd m hS η d _ hy ω').1 h'))]
    rw [this, lintegral_indicator_const (G1_meas m hR η d), one_mul]
  simp_rw [hin]
  rw [setLIntegral_const]
  calc Pcond P S j (G1 m (S := S) η d) * P _ ≤ Pcond P S j (G1 m (S := S) η d) * 1 :=
        mul_le_mul_right prob_le_one _
    _ = _ := mul_one _

end DipMain

section DipLim
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma cup_tendsto (s : ℝ≥0) : Tendsto (fun p : ℕ => cup p s) atTop (𝓝 s) := by
  rw [← NNReal.tendsto_coe]
  have h0 : Tendsto (fun p : ℕ => (s : ℝ) + 1 / 2 ^ p) atTop (𝓝 ((s : ℝ) + 0)) := by
    refine tendsto_const_nhds.add ?_
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  rw [add_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun p => NNReal.coe_le_coe.2 (cup_ge p s)) (fun p => (cup_lt p s).le)

/-- the "no dip within `η + η`" event -/
def noDip (x : ℝ) (T : Ω → WithTop ℝ≥0) (η : ℝ≥0) : Set Ω :=
  {ω | T ω ≠ ⊤ ∧ ∀ s : ℝ≥0, s ≤ η + η →
    Xbar m S x ((T ω).untopD 0) ω ≤ Xbar m S x ((T ω).untopD 0 + s) ω}

lemma noDip_le (hS : IsSetting m P S) (x : ℝ) (hx : 0 < x) (T : Ω → WithTop ℝ≥0)
    (hT : IsStoppingTime S.ℱ T) (η : ℝ≥0) (hη : 0 < η) (d : ℝ) (hd : 0 < d) :
    P (noDip m (S := S) x T η) ≤ ∑ j : Fin 2, Pcond P S j (G1 m (S := S) η d) := by
  have hR := reg_of m P S hS
  set A : ℕ → Set Ω := fun p => {ω | upT p T ω ≠ ⊤ ∧
        (fun r => Xbar m S x ((upT p T ω).untopD 0 + r) ω) ∈ Gd η d} with hA
  have hsub : noDip m (S := S) x T η ⊆ ⋃ N, ⋂ p ≥ N, A p := by
    intro ω hω
    obtain ⟨hT', hnd⟩ := hω
    set L := (T ω).untopD 0 with hLdef
    have hXL : 0 < Xbar m S x L ω := by unfold Xbar; positivity
    have hc : Tendsto (fun p => Xbar m S x (cup p L) ω) atTop (𝓝 (Xbar m S x L ω)) :=
      ((Xbar_cont m hR x ω).tendsto L).comp (cup_tendsto L)
    have hed : 1 < Real.exp d := by linarith [Real.add_one_lt_exp (ne_of_gt hd)]
    have h1 : ∀ᶠ p in atTop, Xbar m S x (cup p L) ω < Real.exp d * Xbar m S x L ω :=
      hc.eventually (gt_mem_nhds (by nlinarith))
    have h2 : ∀ᶠ p : ℕ in atTop, (1 : ℝ) / 2 ^ p ≤ η := by
      have : Tendsto (fun p : ℕ => (1 : ℝ) / 2 ^ p) atTop (𝓝 0) := by
        simp_rw [one_div]
        exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      exact this.eventually (ge_mem_nhds (by exact_mod_cast hη))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
    refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun p hp => ?_⟩
    obtain ⟨hp1, hp2⟩ := hN p hp
    refine ⟨(upT_ne_top p T ω).2 hT', ?_⟩
    rw [upT_untop p T ω hT']
    intro q hq
    simp only [add_zero]
    have hcg := cup_ge p L
    have hcl : cup p L ≤ L + η := by
      rw [← NNReal.coe_le_coe]; push_cast
      linarith [cup_lt p L]
    have hs : cup p L - L + (q : ℝ).toNNReal ≤ η + η :=
      add_le_add (tsub_le_iff_left.2 hcl) hq
    have hnd' := hnd _ hs
    rw [← add_assoc, add_tsub_cancel_of_le hcg] at hnd'
    refine le_trans ?_ hnd'
    have hpos := Real.exp_pos (-d)
    calc Real.exp (-d) * Xbar m S x (cup p L) ω ≤ Real.exp (-d) * (Real.exp d * Xbar m S x L ω) :=
          mul_le_mul_of_nonneg_left hp1.le hpos.le
      _ = Xbar m S x L ω := by rw [← mul_assoc, ← Real.exp_add]; simp
  have hmono : Monotone fun N => ⋂ p ≥ N, A p := by
    intro N N' hNN' ω h
    exact mem_iInter₂.2 fun p hp => mem_iInter₂.1 h p (le_trans hNN' hp)
  calc P (noDip m (S := S) x T η) ≤ P (⋃ N, ⋂ p ≥ N, A p) := measure_mono hsub
    _ = ⨆ N, P (⋂ p ≥ N, A p) := hmono.directed_le.measure_iUnion
    _ ≤ _ := iSup_le fun N =>
        (measure_mono (iInter₂_subset N (le_refl N))).trans (dip_level m hS x hx T hT η d N)

lemma G1_tendsto (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hS : IsSetting m P S) (η : ℝ≥0) (hη : 0 < η) (j : Fin 2) :
    Tendsto (fun k : ℕ => Pcond P S j (G1 m (S := S) η (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS j
  set s : ℕ → Set Ω := fun k => G1 m (S := S) η (1 / ((k : ℝ) + 1)) with hsdef
  have hanti : Antitone s := by
    intro k k' hkk' ω hω q hq
    refine le_trans ?_ (hω q hq)
    apply Real.exp_le_exp.2
    have : (1 : ℝ) / ((k' : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkk' 1)
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := Pcond P S j)
    (fun k => (G1_meas m hR η _).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  -- the intersection is null
  have hdip := Xbar_immediate_dip m hδ hσ hp P S hS
  have hnull : Pcond P S j (⋂ k, s k) = 0 := by
    apply cond_absolutelyContinuous
    set N : Set Ω := {ω | ∀ q : ℚ, (q : ℝ).toNNReal ≤ η → 1 ≤ Xbar m S 1 (q : ℝ).toNNReal ω}
      with hN
    have hsubN : (⋂ k, s k) ⊆ N := by
      intro ω hω q hq
      have hlim : Tendsto (fun k : ℕ => Real.exp (-(1 / ((k : ℝ) + 1)))) atTop (𝓝 1) := by
        have h0 : Tendsto (fun k : ℕ => -(1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
          simpa using this
        have := (Real.continuous_exp.tendsto 0).comp h0
        rw [Real.exp_zero] at this
        exact this
      exact le_of_tendsto' hlim fun k => (mem_iInter.1 hω k) q hq
    have hNnull : P N = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hdip] with ω hω hbad
      obtain ⟨s0, hs0, hX⟩ := hω η hη
      have hcont := (Xbar_cont m hR 1 ω).continuousAt (x := s0)
      obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1
        (hcont.eventually (gt_mem_nhds hX))
      have hgap : (0 : ℝ) < min ε ((η : ℝ) - s0) := lt_min hε (by
        have : (s0 : ℝ) < η := by exact_mod_cast hs0
        linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (s0 : ℝ) < s0 + min ε ((η : ℝ) - s0) by linarith)
      have hq0 : (0 : ℝ) ≤ q := le_trans s0.2 hq1.le
      have hqc : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
      have hqη : (q : ℝ).toNNReal ≤ η := by
        rw [← NNReal.coe_le_coe, hqc]
        linarith [min_le_right ε ((η : ℝ) - s0)]
      have hd : dist (q : ℝ).toNNReal s0 < ε := by
        rw [NNReal.dist_eq, hqc, abs_of_nonneg (by linarith)]
        linarith [min_le_left ε ((η : ℝ) - s0)]
      exact absurd (hbad q hqη) (not_le.2 (hεb hd))
    exact measure_mono_null hsubN hNnull
  rw [hnull] at ht
  exact ht

/-- Immediate dip after an arbitrary stopping time. -/
theorem dst_main (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hS : IsSetting m P S) (x : ℝ) (hx : 0 < x) (T : Ω → WithTop ℝ≥0)
    (hT : IsStoppingTime S.ℱ T) :
    ∀ᵐ ω ∂P, T ω ≠ ⊤ → ∀ h : ℝ≥0, 0 < h → ∃ s : ℝ≥0, s < h ∧
      Xbar m S x ((T ω).untopD 0 + s) ω < Xbar m S x ((T ω).untopD 0) ω := by
  have hnull : ∀ k : ℕ, P (noDip m (S := S) x T ((1 : ℝ≥0) / ((k : ℝ≥0) + 1))) = 0 := by
    intro k
    have hη : (0 : ℝ≥0) < (1 : ℝ≥0) / ((k : ℝ≥0) + 1) := by positivity
    refine le_antisymm ?_ bot_le
    have ht : Tendsto (fun i : ℕ => ∑ j : Fin 2, Pcond P S j
        (G1 m (S := S) ((1 : ℝ≥0) / ((k : ℝ≥0) + 1)) (1 / ((i : ℝ) + 1)))) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin 2))
        (fun j _ => G1_tendsto m hδ hσ hp hS _ hη j)
      simpa using this
    exact ge_of_tendsto' ht fun i => noDip_le m hS x hx T hT _ hη _ (by positivity)
  have hall := ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (hnull k)
  filter_upwards [hall] with ω hω hT' h hh
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (h : ℝ))
  have hω' := hω k
  simp only [noDip, Set.mem_setOf_eq, not_and, not_forall, not_le] at hω'
  obtain ⟨s, hs, hlt⟩ := hω' hT'
  refine ⟨s, lt_of_le_of_lt hs ?_, hlt⟩
  rw [← NNReal.coe_lt_coe]
  push_cast
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hk' : (2 : ℝ) < k * h := by rwa [div_lt_iff₀ hh'] at hk
  rw [← two_mul, mul_one_div, div_lt_iff₀ (by positivity)]
  nlinarith

end DipLim
end MFIrrevDST

open MeasureTheory ProbabilityTheory Filter Set MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (x : ℝ) (hx : 0 < x) (T : Ω → WithTop ℝ≥0) (hT : IsStoppingTime S.ℱ T) :
    ∀ᵐ ω ∂P, T ω ≠ ⊤ → ∀ h : ℝ≥0, 0 < h → ∃ s : ℝ≥0, s < h ∧
      Xbar m S x ((T ω).untopD 0 + s) ω < Xbar m S x ((T ω).untopD 0) ω :=
  MFIrrevDST.dst_main m hδ hσ hp hS x hx T hT
