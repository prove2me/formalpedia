-- Prove2me | solution 1 for Young.Hybrid.mellinI_succ
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:36.166018+00:00
-- url     : https://prove2.me/submissions/6130dd84-c2ae-49e2-a9fc-78bd533cf208

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_65.hex_c4.Thm_Young_Hybrid_continuous_wDer
import Mathlib

/-!
# The Mellin step of Proposition 5.3 (blueprint, stage 7)

For the smooth weight `w` (supported in `(1/4, 2)`), a Dirichlet series `Z(s) = Σ aₙ n^{-s}` with a
simple pole at `s = 1` (`Z = E/(s-1) + F` with `E`, `F` holomorphic on `Re s > 0`) and polynomial
growth on vertical lines, `mellin_shift` gives, for `X > 0` and `0 < ε < 1`,
`Σ aₙ w(n/X) = w̃(1) X E(1) + (1/2π) ∫ w̃(ε + it) X^{ε+it} Z(ε + it) dt`.

The ingredients are the decay `w̃(σ + it) ≪ (1 + |t|)^{-3}` (three integrations by parts,
`norm_mellinW_le`), Mellin inversion on `Re s = 2`, the interchange of sum and integral, and the
contour shift of stage 6. `mellin_shift_zCont` specialises it to `Z_{c,d}` of Lemma 5.1.
-/

open MeasureTheory Set Complex Filter Topology intervalIntegral

namespace Young.Hybrid



theorem hasDerivAt_wDer (w : YWeight) (j : ℕ) (u : ℝ) :
    HasDerivAt (wDer w j) (wDer w (j + 1) u) u := by
  have h : Differentiable ℝ (iteratedDeriv j w.w) :=
    w.smooth.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)
  have := (h u).hasDerivAt.ofReal_comp
  rw [← iteratedDeriv_succ] at this
  exact this



theorem tsupport_w_subset (w : YWeight) : tsupport w.w ⊆ Icc (1 / 4) 2 :=
  closure_minimal (fun x hx ↦ ⟨(w.supp x hx).1.le, (w.supp x hx).2.le⟩) isClosed_Icc

theorem wDer_eq_zero (w : YWeight) (j : ℕ) {u : ℝ} (hu : u ∉ Icc (1 / 4 : ℝ) 2) :
    wDer w j u = 0 := by
  have h : u ∉ Function.support (iteratedFDeriv ℝ j w.w) :=
    fun h ↦ hu (tsupport_w_subset w (support_iteratedFDeriv_subset j h))
  rw [Function.notMem_support] at h
  simp [wDer, iteratedDeriv_eq_iteratedFDeriv, h]







theorem continuousOn_ofReal_cpow (c : ℂ) :
    ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ c) (Icc (1 / 8) 4) := fun u hu ↦ by
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  exact (continuous_ofReal.continuousAt.cpow continuousAt_const
    (ofReal_mem_slitPlane.2 hu0)).continuousWithinAt













































end Young.Hybrid



open MeasureTheory Set Complex Filter Topology intervalIntegral
open Young
open Young.Hybrid

theorem solution (w : YWeight) (j : ℕ) {s : ℂ} (hs : s + j ≠ 0) :
    mellinI w j s = -(1 / (s + j)) * mellinI w (j + 1) s := by
  have hb : ∀ x ∈ uIcc (1 / 8 : ℝ) 4, 0 < x := fun x hx ↦ by
    rw [uIcc_of_le (by norm_num)] at hx; linarith [hx.1]
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1 / 8 : ℝ)) (b := 4)
    (u := wDer w j) (u' := wDer w (j + 1))
    (v := fun y : ℝ ↦ (y : ℂ) ^ (s + j - 1 + 1) / (s + j - 1 + 1))
    (v' := fun y : ℝ ↦ (y : ℂ) ^ (s + j - 1))
    (fun x _ ↦ hasDerivAt_wDer w j x)
    (fun x hx ↦ hasDerivAt_ofReal_cpow_const' (hb x hx).ne' (by
      intro h; apply hs; linear_combination h))
    ((continuous_wDer w (j + 1)).intervalIntegrable _ _)
    (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num)]
      exact continuousOn_ofReal_cpow _)
  rw [wDer_eq_zero w j (by norm_num), wDer_eq_zero w j (by norm_num)] at key
  simp only [zero_mul, sub_zero, zero_sub, sub_add_cancel] at key
  have e1 : mellinI w j s = ∫ u in (1 / 8 : ℝ)..4, wDer w j u * (u : ℂ) ^ (s + j - 1) :=
    intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
  rw [e1, key, mellinI, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  push_cast
  field_simp
  ring_nf
