-- Prove2me | solution 1 for AddLogReg.Discrete.eq_20
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T09:37:48.392425+00:00
-- url     : https://prove2.me/submissions/f1b09367-eeaf-4395-8b4a-2e08bd9c7d20

import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_98.hex_63.Def_AddLogReg_Discrete_Setting

open MeasureTheory ProbabilityTheory

open AddLogReg.Discrete AddLogReg.ExpCrit

private noncomputable def weight {X : Type*} (F : X → ℝ) (z : X × Bool) : ℝ :=
  Real.exp (-(sgn z.2 * F z.1))

private theorem splitMass {X : Type*} [MeasurableSpace X]
    (ν : Measure (X × Bool)) [IsProbabilityMeasure ν] (F : X → ℝ) (hF : Measurable F)
    (hJ : J ν F < ⊤) (f : X → ℝ) (hf : Measurable f) (a b : ℝ) :
    let D := ∫ z, weight F z ∂ν
    let g := fun z : X × Bool => weight F z * (if sgn z.2 = f z.1 then a else b)
    Integrable g ν ∧ (∫ z, g z ∂ν) = D * ((1 - err ν F f) * a + err ν F f * b) ∧
      0 < D := by
  classical
  intro D g
  have hm : Measurable (fun z : X × Bool => sgn z.2) :=
    (show Measurable sgn from measurable_of_finite _).comp measurable_snd
  have hw : Integrable (weight F) ν := by
    refine ⟨(Real.measurable_exp.comp (hm.mul (hF.comp measurable_fst)).neg).aestronglyMeasurable, ?_⟩
    unfold weight
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun z => (Real.exp_pos _).le))]
    exact hJ
  have hd : 0 < D := integral_exp_pos hw
  let miss := {z : X × Bool | sgn z.2 ≠ f z.1}
  have hmiss : MeasurableSet miss := (measurableSet_eq_fun hm (hf.comp measurable_fst)).compl
  let v := miss.indicator (weight F)
  have hv : Integrable v ν := hw.indicator hmiss
  have he : err ν F f = (∫ z, v z ∂ν) / D := by
    unfold err wExp
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : sgn z.2 = f z.1 <;> simp [v, miss, h, weight]
  have hg : g = fun z => a * weight F z + (b - a) * v z := by
    funext z
    by_cases h : sgn z.2 = f z.1 <;> simp [g, v, miss, h] <;> ring
  rw [hg]
  refine ⟨(hw.const_mul a).add (hv.const_mul (b - a)), ?_, hd⟩
  rw [integral_add (hw.const_mul a) (hv.const_mul (b-a)), integral_const_mul, integral_const_mul, he]
  change a * D + _ = _
  field_simp [hd.ne']
  ring

private theorem weightedSplit {X : Type*} [MeasurableSpace X]
    (ν : Measure (X × Bool)) [IsProbabilityMeasure ν] (F : X → ℝ) (hF : Measurable F)
    (hJ : J ν F < ⊤) (f : X → ℝ) (hf : Measurable f) (a b : ℝ) :
    wExp ν F (fun x y => if sgn y = f x then a else b) =
      (1 - err ν F f) * a + err ν F f * b := by
  obtain ⟨_, h, hd⟩ := splitMass ν F hF hJ f hf a b
  unfold wExp
  change (∫ z, weight F z * _ ∂ν) / (∫ z, weight F z ∂ν) = _
  rw [h, mul_div_cancel_left₀ _ hd.ne']

private theorem labelCases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

private theorem labelExp (c y s : ℝ) (hy : y = 1 ∨ y = -1) (hs : s = 1 ∨ s = -1) :
    Real.exp (-(c*y*s)) = (if y = s then Real.exp (-c) else Real.exp c) ∧
      y*s*Real.exp (-(c*y*s)) = (if y = s then Real.exp (-c) else -Real.exp c) := by
  rcases hy with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

private theorem balance (e : ℝ) (he0 : 0 < e) (he1 : e < 1) :
    1 - e = e * Real.exp (lineSearchCoeff e) ^ 2 := by
  have h : Real.exp (lineSearchCoeff e) ^ 2 = (1-e)/e := by
    rw [← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * lineSearchCoeff e = Real.log ((1-e)/e) by unfold lineSearchCoeff; push_cast; ring]
    exact Real.exp_log (div_pos (sub_pos.mpr he1) he0)
  rw [h]
  field_simp

theorem solution {X : Type*} [MeasurableSpace X]
    (ν : Measure (X × Bool)) [IsProbabilityMeasure ν] (F : X → ℝ) (hF : Measurable F)
    (hJ : AddLogReg.ExpCrit.J ν F < ⊤) (f : X → ℝ) (hf : Measurable f) (hpm : IsPMOne f)
    (he0 : 0 < err ν F f) (he1 : err ν F f < 1) :
    (∀ c' : ℝ,
      wExp ν F (fun x b => Real.exp (-(lineSearchCoeff (err ν F f) * AddLogReg.ExpCrit.sgn b * f x))) ≤
        wExp ν F (fun x b => Real.exp (-(c' * AddLogReg.ExpCrit.sgn b * f x)))) ∧
    (∀ c' : ℝ,
      wExp ν F (fun x b => Real.exp (-(c' * AddLogReg.ExpCrit.sgn b * f x))) ≤
          wExp ν F (fun x b => Real.exp (-(lineSearchCoeff (err ν F f) * AddLogReg.ExpCrit.sgn b * f x))) →
        c' = lineSearchCoeff (err ν F f)) := by
  let e := err ν F f
  let c := lineSearchCoeff e
  let L (t : ℝ) := (1 - e) * Real.exp (-t) + e * Real.exp t
  have hL (t : ℝ) : wExp ν F (fun x b => Real.exp (-(t * sgn b * f x))) = L t := by
    rw [show (fun x b => Real.exp (-(t * sgn b * f x))) =
      (fun x b => if sgn b = f x then Real.exp (-t) else Real.exp t) from
        funext fun x => funext fun b => (labelExp t _ _ (labelCases b) (hpm x)).1]
    exact weightedSplit ν F hF hJ f hf _ _
  have hgap (t : ℝ) : L t - L c = e * (Real.exp t - Real.exp c)^2 / Real.exp t := by
    dsimp only [L]
    rw [balance e he0 he1, Real.exp_neg, Real.exp_neg]
    change e * Real.exp c ^ 2 * _ + _ - (e * Real.exp c ^ 2 * _ + _) = _
    field_simp
    ring
  simp only [hL]
  constructor
  · intro t
    have hn : 0 ≤ e * (Real.exp t - Real.exp c)^2 / Real.exp t :=
      div_nonneg (mul_nonneg he0.le (sq_nonneg _)) (Real.exp_pos _).le
    change L c ≤ L t
    linarith [hgap t]
  · intro t ht
    change L t ≤ L c at ht
    change t = c
    by_contra hne
    have hpos : 0 < e * (Real.exp t - Real.exp c)^2 / Real.exp t := by
      exact div_pos (mul_pos he0 (sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => hne (Real.exp_injective h))))) (Real.exp_pos _)
    linarith [hgap t]
