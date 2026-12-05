-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.supImpulseDyadicPathConvergenceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:01:31.244533+00:00
-- url     : https://prove2.me/submissions/77f9da43-4ca7-4146-a9df-213574164473

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_7b.hex_e4.Thm_Kyprianou_Ch08_StageB_sup_impulse_reserve_bounds_actual_reflection
import Theorems.hex_10.hex_09.Thm_Kyprianou_Ch08_StageB_strict_ruin_clock_tendsto_of_uniform_lag
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (x a : ℝ) (hx : 0 ≤ x) (N : ℕ) (h0 : X 0 w = 0)
    (hr : ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hb : ∀ t : ℝ≥0, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s w}) :
    let e := fun n : ℕ => supImpulseSpacing (n+N)
    let U := fun t : ℝ≥0 => a - reflectAtSup X x t w
    let V := fun n (t : ℝ≥0) => supImpulseReserve X x a (e n) t w
    let τ := reflectedSupExit X x a w
    let τn := fun n => supImpulseRuin X x a (e n) w
    (Antitone τn ∧ (∀ n, τ ≤ τn n) ∧ Tendsto τn atTop (𝓝 τ)) ∧
    ∀ t, Antitone (fun n => V n t) ∧ (∀ n, U t ≤ V n t) ∧
      Tendsto (fun n => V n t) atTop (𝓝 (U t)) := by
  intro e U V τ τn
  have hePos (n : ℕ) : 0 < e n := pow_pos (by norm_num) _
  have he0 : Tendsto e atTop (𝓝 (0 : ℝ)) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num : (1/2 : ℝ) < 1)).mul_const ((1/2 : ℝ)^N)
    simpa only [zero_mul, e, supImpulseSpacing, pow_add] using h
  have hv (n : ℕ) (t : ℝ≥0) :=
    sup_impulse_reserve_bounds_actual_reflection X w x a (e n) hx (hePos n) h0 hr hb t
  have hL (n : ℕ) (t : ℝ≥0) : U t ≤ V n t := (hv n t).1
  have hH (n : ℕ) (t : ℝ≥0) : V n t ≤ U t + e n := (hv n t).2.1
  have hMul (i j : ℕ) (hij : i ≤ j) : (((2 ^ (j-i) : ℕ) : ℝ) * e j) = e i := by
    have h := show j+N = (i+N)+(j-i) by omega
    simp only [e,supImpulseSpacing,Nat.cast_pow,Nat.cast_ofNat]
    rw [h,pow_add]
    rw [show (2 : ℝ)^(j-i) * ((1/2 : ℝ)^(i+N) * (1/2 : ℝ)^(j-i)) =
        (2 * (1/2) : ℝ)^(j-i) * (1/2 : ℝ)^(i+N) by rw [mul_pow]; ring]
    norm_num
  have hA (t : ℝ≥0) : Antitone (fun n => V n t) := by
    intro i j hij
    have h := (hv j t).2.2 (2^(j-i)) (by positivity)
    rwa [hMul i j hij] at h
  have hT : Antitone τn := by
    intro i j hij
    change tauMinus (supImpulseReserve X x a (e j)) 0 w ≤
      tauMinus (supImpulseReserve X x a (e i)) 0 w
    apply le_sInf
    rintro _ ⟨r, hr0, rfl, hi⟩
    exact sInf_le ⟨r, hr0, rfl, (hA r hij).trans_lt hi⟩
  have hτ : tauMinus (fun t (_ : Unit) => U t) 0 () = τ := by
    unfold U τ tauMinus reflectedSupExit tauPlus
    simp only [sub_neg]
  have hτn (n : ℕ) : tauMinus (fun t (_ : Unit) => V n t) 0 () = τn n := rfl
  have hT' := strict_ruin_clock_tendsto_of_uniform_lag U V e he0 hL hH
  change (∀ n, tauMinus (fun t (_ : Unit) => U t) 0 () ≤ tauMinus (fun t (_ : Unit) => V n t) 0 ()) ∧
    Tendsto (fun n => tauMinus (fun t (_ : Unit) => V n t) 0 ()) atTop
      (𝓝 (tauMinus (fun t (_ : Unit) => U t) 0 ())) at hT'
  rw [hτ] at hT'
  simp_rw [hτn] at hT'
  refine ⟨⟨hT,hT'.1,hT'.2⟩, fun t => ⟨hA t,fun n => hL n t,?_⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add he0) (fun n => hL n t) (fun n => hH n t)
