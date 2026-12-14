-- Prove2me | solution 1 for DriftVarCtrl.FixedLB.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:46:59.534962+00:00
-- url     : https://prove2.me/submissions/5b37c4e1-81e7-4c8a-bf8f-fddc417a8b70

import Mathlib
import Definitions.hex_b7.hex_35.Def_DriftVarCtrl_FixedLB_Model
import Definitions.hex_e2.hex_1d.Def_DriftVarCtrl_FixedLB_Constants
import Definitions.hex_2c.hex_6f.Def_DriftVarCtrl_FixedLB_TwoInterval

open DriftVarCtrl.FixedLB

/-- The effective drift `v₁ = 2μ₁/σ₁²` is positive. -/
private lemma lemma9_v_one_pos (p : Params) : 0 < v p .one := by
  have h : v p .one = 2 * p.μ₁ / p.σ₁ ^ 2 := rfl
  rw [h]
  exact div_pos (mul_pos two_pos p.hμ₁) (pow_pos p.hσ₁ 2)

/-- The effective drift `v₂ = 2μ₂/σ₂²` is positive. -/
private lemma lemma9_v_two_pos (p : Params) : 0 < v p .two := by
  have h : v p .two = 2 * p.μ₂ / p.σ₂ ^ 2 := rfl
  rw [h]
  exact div_pos (mul_pos two_pos p.hμ₂) (pow_pos p.hσ₂ 2)

/-- The derivative of `y ↦ exp (-w y)` at `x` is `exp (-w x) * (-w)`. -/
private lemma lemma9_hasDerivAt_exp (w x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-w * y)) (Real.exp (-w * x) * (-w)) x := by
  have h := ((hasDerivAt_id x).const_mul (-w)).exp
  simpa using h

/-- First derivative of the control-2 branch:
`V_{SU}′(x) = -(h₂/μ₂) + A₃ · (e^{-v₂x} · (-v₂))`. -/
private lemma lemma9_hasDerivAt_VSU (p : Params) (S h₂' x : ℝ) :
    HasDerivAt (VSU p S h₂')
      (-(h₂' / p.μ₂) + A3 p S h₂' * (Real.exp (-v p .two * x) * (-v p .two))) x := by
  have hlin : HasDerivAt (fun y : ℝ => -(h₂' / p.μ₂) * y) (-(h₂' / p.μ₂)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(h₂' / p.μ₂))
  have hexp := ((lemma9_hasDerivAt_exp (v p .two) x).sub_const
    (Real.exp (-v p .two * p.U))).const_mul (A3 p S h₂')
  exact (hlin.add_const ((p.M * p.μ₂ + h₂' * p.U) / p.μ₂)).add hexp

/-- The derivative of `V_{SU}` as an explicit function of `x`. -/
private lemma lemma9_deriv_VSU (p : Params) (S h₂' : ℝ) :
    deriv (VSU p S h₂') =
      fun x => -(h₂' / p.μ₂) + A3 p S h₂' * (Real.exp (-v p .two * x) * (-v p .two)) := by
  funext x
  exact (lemma9_hasDerivAt_VSU p S h₂' x).deriv

/-- Second derivative of the control-2 branch:
`V_{SU}″(x) = A₃ · (e^{-v₂x} · (-v₂) · (-v₂))`. -/
private lemma lemma9_hasDerivAt_deriv_VSU (p : Params) (S h₂' x : ℝ) :
    HasDerivAt
      (fun y : ℝ => -(h₂' / p.μ₂) + A3 p S h₂' * (Real.exp (-v p .two * y) * (-v p .two)))
      (A3 p S h₂' * (Real.exp (-v p .two * x) * (-v p .two) * (-v p .two))) x :=
  (((lemma9_hasDerivAt_exp (v p .two) x).mul_const (-v p .two)).const_mul
    (A3 p S h₂')).const_add (-(h₂' / p.μ₂))

/-- Closed form of `F₁`: with `K = h₁ - μ₁h₂/μ₂` and `D = A₃ v₂ (σ₁²/2)(v₂ - v₁)`,
`F₁(S, x, h₂) = K + D e^{-v₂x}`. The coefficient `A₃` is never unfolded. -/
private lemma lemma9_F1_eq (p : Params) (S x h₂' : ℝ) :
    F1 p S x h₂' =
      (p.h₁ - p.μ₁ * h₂' / p.μ₂)
        + A3 p S h₂' * v p .two * (p.σ₁ ^ 2 / 2) * (v p .two - v p .one)
          * Real.exp (-v p .two * x) := by
  unfold F1
  rw [lemma9_deriv_VSU, (lemma9_hasDerivAt_deriv_VSU p S h₂' x).deriv]
  -- `μ₁ = (σ₁²/2) v₁`, which turns `σ₁²/2 · v₂ - μ₁` into `(σ₁²/2)(v₂ - v₁)`
  have hσ : p.σ₁ ≠ 0 := p.hσ₁.ne'
  have hμ : p.μ₁ = p.σ₁ ^ 2 / 2 * v p .one := by
    have h : v p .one = 2 * p.μ₁ / p.σ₁ ^ 2 := rfl
    rw [h]
    field_simp
  linear_combination (-(A3 p S h₂' * Real.exp (-v p .two * x) * v p .two)) * hμ

/-- The constant term `K = h₁ - μ₁h₂/μ₂` is positive as soon as `h₂ < dᵁ₁Δh₁ + h*₂`:
indeed `dᵁ₁Δh₁ + h*₂ = μ₂h₁/μ₁ - QΔh₁` with `Q > 0`. -/
private lemma lemma9_K_pos (p : Params) (hv : v p .one < v p .two) (h1 : 0 < Δh p .one)
    (h₂' : ℝ) (hlt : h₂' < dU1 p * Δh p .one + hstar p .two) :
    0 < p.h₁ - p.μ₁ * h₂' / p.μ₂ := by
  -- `e^{-v₁U} < 1`
  have hE : Real.exp (-v p .one * p.U) < 1 := by
    rw [Real.exp_lt_one_iff]
    have := mul_pos (lemma9_v_one_pos p) p.hU
    linarith
  -- positivity of `Q = (σ₂²/σ₁²)(v₂ - v₁) · U e^{-v₁U}/(1 - e^{-v₁U})`
  have hQ : 0 < p.σ₂ ^ 2 / p.σ₁ ^ 2 * (v p .two - v p .one)
      * (p.U * Real.exp (-v p .one * p.U) / (1 - Real.exp (-v p .one * p.U))) :=
    mul_pos (mul_pos (div_pos (pow_pos p.hσ₂ 2) (pow_pos p.hσ₁ 2)) (sub_pos.mpr hv))
      (div_pos (mul_pos p.hU (Real.exp_pos _)) (sub_pos.mpr hE))
  -- the `μ₂/μ₁` part of `dᵁ₁` contributes exactly `μ₂h₁/μ₁`
  have hd : Δh p .one = p.h₁ + p.M * p.μ₁ / p.U := by
    have h : Δh p .one = p.h₁ - -p.M * p.μ₁ / p.U := rfl
    rw [h]
    ring
  have hs : hstar p .two = -p.M * p.μ₂ / p.U := rfl
  have hμ₁ : p.μ₁ ≠ 0 := p.hμ₁.ne'
  have hU : p.U ≠ 0 := p.hU.ne'
  have hlin : p.μ₂ / p.μ₁ * Δh p .one + hstar p .two = p.μ₂ * p.h₁ / p.μ₁ := by
    rw [hd, hs]
    field_simp
    ring
  have key : dU1 p * Δh p .one + hstar p .two
      = p.μ₂ * p.h₁ / p.μ₁
        - p.σ₂ ^ 2 / p.σ₁ ^ 2 * (v p .two - v p .one)
          * (p.U * Real.exp (-v p .one * p.U) / (1 - Real.exp (-v p .one * p.U)))
          * Δh p .one := by
    rw [← hlin]
    unfold dU1
    ring
  -- hence `h₂ < μ₂h₁/μ₁`, that is `μ₁h₂/μ₂ < h₁`
  have hlt' : h₂' < p.μ₂ * p.h₁ / p.μ₁ := by
    have := mul_pos hQ h1
    linarith
  have h2 : h₂' * p.μ₁ < p.μ₂ * p.h₁ := (lt_div_iff₀ p.hμ₁).mp hlt'
  have h3 : p.μ₁ * h₂' / p.μ₂ < p.h₁ := by
    rw [div_lt_iff₀ p.hμ₂]
    linarith
  linarith

theorem solution (p : Params) (hv : v p .one < v p .two) (h1 : 0 < Δh p .one) (h₂' : ℝ)
    (h₂mem : h₂' ∈ Set.Ioo (dL2 p * Δh p .one + hstar p .two) (dU1 p * Δh p .one + hstar p .two))
    (S : ℝ) (hS : S ∈ Set.Icc 0 p.U) (hroot : f1 p S h₂' = 0) :
    ∀ x ∈ Set.Icc S p.U, 0 ≤ F1 p S x h₂' := by
  intro x hx
  have hK : 0 < p.h₁ - p.μ₁ * h₂' / p.μ₂ := lemma9_K_pos p hv h1 h₂' h₂mem.2
  have hw : 0 < v p .two := lemma9_v_two_pos p
  -- the root equation `f₁(S, h₂) = F₁(S, S, h₂) = 0` in closed form: `K + D e^{-v₂S} = 0`
  have hroot' : (p.h₁ - p.μ₁ * h₂' / p.μ₂)
      + A3 p S h₂' * v p .two * (p.σ₁ ^ 2 / 2) * (v p .two - v p .one)
        * Real.exp (-v p .two * S) = 0 := by
    rw [← lemma9_F1_eq]
    exact hroot
  -- `e^{-v₂x} = e^{-v₂S} · e^{-v₂(x - S)}`
  have hsplit : Real.exp (-v p .two * x)
      = Real.exp (-v p .two * S) * Real.exp (-v p .two * (x - S)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  -- `e^{-v₂(x - S)} ≤ 1` because `x ≥ S` and `v₂ > 0`
  have hle : Real.exp (-v p .two * (x - S)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg hw.le (sub_nonneg.mpr hx.1)
    linarith
  -- eliminating `D` with the root equation: `F₁(S, x, h₂) = K (1 - e^{-v₂(x - S)})`
  have hform : F1 p S x h₂'
      = (p.h₁ - p.μ₁ * h₂' / p.μ₂) * (1 - Real.exp (-v p .two * (x - S))) := by
    rw [lemma9_F1_eq, hsplit]
    linear_combination Real.exp (-v p .two * (x - S)) * hroot'
  rw [hform]
  exact mul_nonneg hK.le (sub_nonneg.mpr hle)
