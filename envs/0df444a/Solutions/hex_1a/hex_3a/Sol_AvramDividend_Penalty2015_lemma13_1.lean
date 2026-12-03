-- Prove2me | solution 1 for AvramDividend.Penalty2015.lemma13_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:00.036524+00:00
-- url     : https://prove2.me/submissions/78474078-c004-4756-8dfc-85024c44d453

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set

set_option autoImplicit false

theorem solution (A₁ A₂ A₃ r₁ r₂ r₃ : ℝ)
    (hA₁ : 0 < A₁) (hA₃ : A₃ < 0) (hr₁₂ : r₂ < r₁) (hr₂₃ : r₃ < r₂) :
    ∃ c : ℝ, (∀ x, (fun x : ℝ =>
      A₁ * Real.exp (r₁ * x) + A₂ * Real.exp (r₂ * x) + A₃ * Real.exp (r₃ * x)) x = 0 ↔ x = c) ∧ 0 < deriv (fun x : ℝ =>
      A₁ * Real.exp (r₁ * x) + A₂ * Real.exp (r₂ * x) + A₃ * Real.exp (r₃ * x)) c ∧
      (∀ x < c, (fun x : ℝ =>
      A₁ * Real.exp (r₁ * x) + A₂ * Real.exp (r₂ * x) + A₃ * Real.exp (r₃ * x)) x < 0) ∧ (∀ x > c, 0 < (fun x : ℝ =>
      A₁ * Real.exp (r₁ * x) + A₂ * Real.exp (r₂ * x) + A₃ * Real.exp (r₃ * x)) x) ∧
      ∀ h k : ℝ → ℝ, (∀ x > 0, 0 < k x) →
        (∀ x > 0, HasDerivAt h (k x * (fun x : ℝ =>
      A₁ * Real.exp (r₁ * x) + A₂ * Real.exp (r₂ * x) + A₃ * Real.exp (r₃ * x)) x) x) →
        StrictAntiOn h (Ioc 0 c) ∧ StrictMonoOn h (Ioi 0 ∩ Ici c) := by
  let f := fun x : ℝ => A₁ * Real.exp (r₁ * x) + A₂ * Real.exp (r₂ * x) + A₃ * Real.exp (r₃ * x)
  change ∃ c : ℝ, (∀ x, f x = 0 ↔ x = c) ∧ 0 < deriv f c ∧
    (∀ x < c, f x < 0) ∧ (∀ x > c, 0 < f x) ∧
    ∀ h k : ℝ → ℝ, (∀ x > 0, 0 < k x) →
      (∀ x > 0, HasDerivAt h (k x * f x) x) →
      StrictAntiOn h (Ioc 0 c) ∧ StrictMonoOn h (Ioi 0 ∩ Ici c)
  let a := r₁ - r₂
  let b := r₃ - r₂
  have ha : 0 < a := sub_pos.mpr hr₁₂
  have hb : b < 0 := sub_neg.mpr hr₂₃
  let g := fun x : ℝ => A₁ * Real.exp (a * x) + A₂ + A₃ * Real.exp (b * x)
  have hfactor (x : ℝ) : f x = Real.exp (r₂ * x) * g x := by
    have e₁ : Real.exp (r₁ * x) = Real.exp (r₂ * x) * Real.exp (a * x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [a]
      ring
    have e₃ : Real.exp (r₃ * x) = Real.exp (r₂ * x) * Real.exp (b * x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [b]
      ring
    dsimp only [f, g]
    rw [e₁, e₃]
    ring
  have hgd (x : ℝ) : HasDerivAt g
      (A₁ * a * Real.exp (a * x) + A₃ * b * Real.exp (b * x)) x := by
    convert (((((hasDerivAt_id x).const_mul a).exp).const_mul A₁).add_const A₂).add
      ((((hasDerivAt_id x).const_mul b).exp).const_mul A₃) using 1 <;> first | rfl | simp only [id_eq, mul_one, mul_comm, mul_left_comm, mul_assoc]
  have hgdpos (x : ℝ) : 0 < A₁ * a * Real.exp (a * x) + A₃ * b * Real.exp (b * x) := by
    exact add_pos (mul_pos (mul_pos hA₁ ha) (Real.exp_pos _))
      (mul_pos (mul_pos_of_neg_of_neg hA₃ hb) (Real.exp_pos _))
  have hgmono : StrictMono g := strictMono_of_deriv_pos (fun x => by rw [(hgd x).deriv]; exact hgdpos x)
  have hgcont : Continuous g := continuous_iff_continuousAt.mpr (fun x => (hgd x).continuousAt)
  let C := A₁ + A₂ + A₃
  let L := min 0 ((-1 - C) / (A₃ * b))
  let R := max 0 ((1 - C) / (A₁ * a))
  have hL0 : L ≤ 0 := min_le_left _ _
  have hR0 : 0 ≤ R := le_max_left _ _
  have hAb : 0 < A₃ * b := mul_pos_of_neg_of_neg hA₃ hb
  have hAa : 0 < A₁ * a := mul_pos hA₁ ha
  have hLb : L * (A₃ * b) ≤ -1 - C := (le_div_iff₀ hAb).mp (min_le_right _ _)
  have hRa : 1 - C ≤ R * (A₁ * a) := (div_le_iff₀ hAa).mp (le_max_right _ _)
  have hgL : g L ≤ 0 := by
    have e₁ : Real.exp (a * L) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le hL0)
    have e₃ := Real.add_one_le_exp (b * L)
    have h₁ := mul_le_mul_of_nonneg_left e₁ hA₁.le
    have h₃ := mul_le_mul_of_nonpos_left e₃ hA₃.le
    dsimp only [C] at hLb
    dsimp only [g]
    nlinarith
  have hgR : 0 ≤ g R := by
    have e₁ := Real.add_one_le_exp (a * R)
    have e₃ : Real.exp (b * R) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hb.le hR0)
    have h₁ := mul_le_mul_of_nonneg_left e₁ hA₁.le
    have h₃ := mul_le_mul_of_nonpos_left e₃ hA₃.le
    dsimp only [C] at hRa
    dsimp only [g]
    nlinarith
  obtain ⟨c, hcLR, hgc⟩ := intermediate_value_Icc (hL0.trans hR0) hgcont.continuousOn ⟨hgL, hgR⟩
  have hleft : ∀ x < c, f x < 0 := by
    intro x hx
    rw [hfactor x]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by simpa only [hgc] using hgmono hx)
  have hright : ∀ x > c, 0 < f x := by
    intro x hx
    rw [hfactor x]
    exact mul_pos (Real.exp_pos _) (by simpa only [hgc] using hgmono hx)
  refine ⟨c, ?_, ?_, hleft, hright, ?_⟩
  · intro x
    rw [hfactor x]
    constructor
    · intro hx
      have hgx : g x = 0 := (mul_eq_zero.mp hx).resolve_left (Real.exp_ne_zero _)
      exact hgmono.injective (hgx.trans hgc.symm)
    · rintro rfl
      rw [hgc, mul_zero]
  · have hd := (((hasDerivAt_id c).const_mul r₂).exp).mul (hgd c)
    have hf_eq : f = fun x => Real.exp (r₂ * x) * g x := funext hfactor
    have hd' : HasDerivAt (fun x => Real.exp (r₂ * x) * g x)
        (Real.exp (r₂ * c) * (A₁ * a * Real.exp (a * c) + A₃ * b * Real.exp (b * c))) c := by
      convert hd using 1 <;> first | rfl | simp only [id_eq, mul_one, hgc, mul_zero, zero_add]
    rw [hf_eq, hd'.deriv]
    exact mul_pos (Real.exp_pos (r₂ * c)) (hgdpos c)
  · intro h k hk hder
    constructor
    · apply strictAntiOn_of_deriv_neg (convex_Ioc 0 c)
      · intro x hx
        exact (hder x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hder x hx.1).deriv]
        exact mul_neg_of_pos_of_neg (hk x hx.1) (hleft x hx.2)
    · apply strictMonoOn_of_deriv_pos ((convex_Ioi (0 : ℝ)).inter (convex_Ici c))
      · intro x hx
        exact (hder x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_inter, interior_Ioi, interior_Ici] at hx
        rw [(hder x hx.1).deriv]
        exact mul_pos (hk x hx.1) (hright x hx.2)
