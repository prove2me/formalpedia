-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.subcritical_cumulant_approaches_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T16:17:33.492339+00:00
-- url     : https://prove2.me/submissions/b1f928d3-1a8a-416d-9eb5-31ea341011f5

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_3b.hex_33.Thm_Kyprianou_Ch10_Grey_branching_remainder_compensated
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_77.hex_5a.Thm_Kyprianou_Ch10_Grey_cumulant_exponential_squeeze
import Theorems.hex_a6.hex_b2.Thm_Kyprianou_Ch10_Grey_finite_slope_iff_large_jump_first_moment

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (hk : T.killing = 0) (ρ : ℝ)
    (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hp : 0 < ρ)
    (θ : Time) (hθ : 0 < θ) :
    let v := fun t : Time => u t θ
    (∀ s : ℝ, 0 ≤ s → ρ*s ≤ Mechanism.psi T s.toNNReal) ∧
    AntitoneOn (fun t : ℝ => u t θ) (Ici 0) ∧
    (∀ t : Time, 0 < v t ∧ v t ≤ (θ : ℝ)) ∧
    Tendsto v atTop (nhds 0) ∧
    Tendsto (fun t => Mechanism.psi T (v t).toNNReal / v t) atTop (nhds ρ) := by
  let v := fun t : Time => u t θ
  let ψ := fun r : ℝ => Mechanism.psi T r.toNNReal
  have hM := (finite_slope_iff_large_jump_first_moment T).mp ⟨ρ,hr⟩
  have hLower (s : ℝ) (hs : 0 ≤ s) : ρ*s ≤ ψ s := by
    have H := (branching_remainder_compensated T hk hM ρ hr s.toNNReal).2.2
    rw [Real.coe_toNNReal _ hs] at H
    exact sub_nonneg.mp H
  have hz : ψ 0 = 0 := by simp [ψ,Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hNon (q : Time) : 0 ≤ Mechanism.psi T q := by
    have H := (mul_nonneg hp.le q.coe_nonneg).trans (hLower q q.coe_nonneg)
    simpa [ψ] using H
  have hDec : AntitoneOn (fun t : ℝ => u t θ) (Ici 0) := by
    have H (s : ℝ) (hs : 0 < s) : HasDerivAt (fun r => u r θ) (-ψ (u s θ)) s :=
      (hu.2 s hs.le θ).2.hasDerivAt (Ici_mem_nhds hs)
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s hs => (hu.2 s hs θ).2.continuousWithinAt) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact (H s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(H s hs).deriv]
      exact neg_nonpos.mpr (hNon _)
  let b : ℝ := Mechanism.psi T θ / (θ : ℝ)
  have hθR : 0 < (θ : ℝ) := by exact_mod_cast hθ
  have hBound (q : ℝ) (hq : 0 ≤ q) (hh : q ≤ (θ : ℝ)) : ρ*q ≤ ψ q ∧ ψ q ≤ b*q := by
    refine ⟨hLower q hq,?_⟩
    rcases eq_or_lt_of_le hh with h | h
    · subst q
      rw [show ψ θ = Mechanism.psi T θ by simp [ψ]]
      exact (div_mul_cancel₀ _ hθR.ne').symm.le
    rcases eq_or_lt_of_le hq with H | H
    · simp [← H,hz]
    have hC := (branching_psi_continuous_convex T).2.2.secant_mono_aux1
       (x := (0 : ℝ)) (y := q) (z := (θ : ℝ)) (by simp) θ.coe_nonneg H h
    have hzero : Mechanism.psi T 0 = 0 := by simpa [ψ] using hz
    simp only [Real.toNNReal_zero,Real.toNNReal_coe,hzero,sub_zero,mul_zero,zero_add] at hC
    dsimp [b]
    rw [mul_comm,← mul_div_assoc]
    exact (le_div_iff₀ hθR).mpr (by simpa [ψ,mul_comm] using hC)
  have hB (t : Time) := cumulant_exponential_squeeze T u hu hNon θ ρ b hBound t t.coe_nonneg
  have hv (t : Time) : 0 < v t :=
    (mul_pos hθR (Real.exp_pos _)).trans_le (hB t).1
  have hQ (t : Time) : v t ≤ (θ : ℝ) :=
    (hDec (show (0 : ℝ) ∈ Ici 0 by simp) (mem_Ici.mpr t.coe_nonneg) t.coe_nonneg).trans_eq (hu.1 θ)
  have hV : Tendsto v atTop (nhds 0) := by
    have hE : Tendsto (fun t : Time => (θ : ℝ)*Real.exp (-ρ*(t : ℝ))) atTop (nhds 0) := by
      have hc : Tendsto ((↑) : Time → ℝ) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
      have H := Real.tendsto_exp_atBot.comp (hc.atTop_mul_const_of_neg (neg_lt_zero.mpr hp))
      simpa [Function.comp_def,mul_comm] using H.const_mul (θ : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE (fun t => (hv t).le) (fun t => (hB t).2)
  refine ⟨hLower,hDec,fun t => ⟨hv t,hQ t⟩,hV,?_⟩
  have hZero : Mechanism.psi T 0 = 0 := by simpa [ψ] using hz
  have H : Tendsto (fun r : Time => Mechanism.psi T r / (r : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds ρ) := by
    apply EReal.tendsto_coe.mp
    simpa only [HasRightSlope,hZero,EReal.coe_zero,sub_zero,EReal.coe_div] using hr
  have hVN : Tendsto (fun t => (v t).toNNReal) atTop (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun t => Real.toNNReal_pos.mpr (hv t)⟩
    simpa [Function.comp_def] using continuous_real_toNNReal.continuousAt.tendsto.comp hV
  simpa [Function.comp_def,Real.coe_toNNReal _ (hv _).le] using H.comp hVN
