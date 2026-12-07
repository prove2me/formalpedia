-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.subcritical_flow_reciprocal_gap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:19:42.317414+00:00
-- url     : https://prove2.me/submissions/88658efd-03f0-4976-9a36-8ea72bed5bc5

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_66.hex_6b.Thm_Kyprianou_Ch10_Grey_flow_separation_on_nonzero_strip
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (ψc : Continuous (fun v : ℝ => Mechanism.psi T v.toNNReal))
    (ψp : ∀ v : ℝ, 0 < v → 0 < Mechanism.psi T v.toNNReal)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : 0 ≤ t) (θ : Time)
    (hv : 0 < u t θ) (hm : AntitoneOn (fun r => u r θ) (Ici 0)) :
    Real.exp (ρ*t) * u t θ =
      (θ : ℝ) * Real.exp (-ρ * (∫ s in u t θ..(θ : ℝ),
        (1/(ρ*s) - 1/Mechanism.psi T s.toNNReal))) := by
  let v := u t θ
  let q : ℝ := θ
  have hvq : v ≤ q := (hm (show (0 : ℝ) ∈ Ici 0 by simp) (mem_Ici.mpr ht) ht).trans_eq (hu.1 θ)
  have hq : 0 < q := hv.trans_le hvq
  let ψ := fun s : ℝ => Mechanism.psi T s.toNNReal
  have hp (s : ℝ) (hs : s ∈ Icc v q) : 0 < ψ s := ψp s (hv.trans_le hs.1)
  have hstrip (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) : u r θ ∈ Icc v q := by
    refine ⟨hm (mem_Ici.mpr hr.1) (mem_Ici.mpr ht) hr.2,?_⟩
    exact (hm (show (0 : ℝ) ∈ Ici 0 by simp) (mem_Ici.mpr hr.1) hr.1).trans_eq (hu.1 θ)
  have hSep := Kyprianou.Ch10.Grey.flow_separation_on_nonzero_strip T u hu θ
    hvq (le_rfl : (0 : ℝ) ≤ 0) ht ψc.continuousOn (fun s hs => (hp s hs).ne') hstrip
  rw [hu.1 θ,sub_zero,intervalIntegral.integral_symm] at hSep
  simp only [inv_neg,intervalIntegral.integral_neg,neg_neg] at hSep
  have hSep' : (∫ s in v..q, 1/ψ s) = t := by simpa [v,q,ψ,one_div] using hSep
  have hI₁ : IntervalIntegrable (fun s : ℝ => 1/(ρ*s)) volume v q := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hvq]
    exact continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
      (fun s hs => (mul_pos hρ (hv.trans_le hs.1)).ne')
  have hI₂ : IntervalIntegrable (fun s : ℝ => 1/ψ s) volume v q := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hvq]
    exact continuousOn_const.div ψc.continuousOn (fun s hs => (hp s hs).ne')
  have hLinear : (∫ s in v..q, 1/(ρ*s)) = ρ⁻¹ * Real.log (q/v) := by
    simp_rw [one_div, mul_inv]
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hv hq]
  change Real.exp (ρ*t)*v = q * Real.exp (-ρ*(∫ s in v..q, 1/(ρ*s)-1/ψ s))
  rw [intervalIntegral.integral_sub hI₁ hI₂,hLinear,hSep']
  have hExp : -ρ*(ρ⁻¹*Real.log (q/v)-t) = Real.log (v/q)+ρ*t := by
    rw [Real.log_div hq.ne' hv.ne',Real.log_div hv.ne' hq.ne']
    field_simp [hρ.ne']
    <;> ring
  rw [hExp,Real.exp_add,Real.exp_log (div_pos hv hq)]
  field_simp [hq.ne'] <;> rfl
