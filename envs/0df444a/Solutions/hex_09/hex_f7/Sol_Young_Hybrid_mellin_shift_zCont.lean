-- Prove2me | solution 1 for Young.Hybrid.mellin_shift_zCont
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:19:15.648561+00:00
-- url     : https://prove2.me/submissions/e7d507b1-f5b2-458d-86e9-c44940e8e532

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
import Theorems.hex_81.hex_02.Thm_Young_Hybrid_differentiableAt_deltaFac
import Theorems.hex_3a.hex_0e.Thm_Young_Hybrid_differentiableAt_nuFac
import Theorems.hex_3c.hex_8f.Thm_Young_Hybrid_differentiableOn_eProd
import Theorems.hex_75.hex_ef.Thm_Young_Hybrid_mellin_shift
import Theorems.hex_c6.hex_97.Thm_Young_Hybrid_norm_zCont_le
import Theorems.hex_ce.hex_bb.Thm_Young_Hybrid_summable_norm_zTerm
import Theorems.hex_b3.hex_9c.Thm_Young_Hybrid_zSeries_hasSum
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































































end Young.Hybrid



open MeasureTheory Set Complex Filter Topology intervalIntegral
open Young
open Young.Hybrid

/-- **Prop 5.3, analytic core**: the Mellin step for `Z_{c,d}` of Lemma 5.1. The main term is
`w̃(1) X P(1) ν_c(1) δ_d^{(c)}(1)`, with `P(1) = ζ(2)ζ(3)/ζ(6)` (`eProd_one`). -/
theorem solution (w : YWeight) {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) (hε1 : ε < 1)
    {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) :
    HasSum (fun n ↦ zCoef c d n * w.w (n / X))
      (mellinW w 1 * X * (eProd 1 * nuFac c 1 * deltaFac c d 1) + 1 / (2 * Real.pi) *
        ∫ y : ℝ, mellinW w (ε + y * I) * (X : ℂ) ^ (ε + y * I) * zCont c d (ε + y * I)) := by
  refine mellin_shift w hX hε hε1 (a := fun n ↦ zCoef c d n) (Z := zCont c d)
    (E := fun s ↦ eProd s * nuFac c s * deltaFac c d s)
    (F := fun s ↦ riemannZeta₀ s * (eProd s * nuFac c s * deltaFac c d s))
    (fun y ↦ zSeries_hasSum hc hd (by simp)) ?_ ?_ ?_ ?_ ?_
  · refine (summable_norm_zTerm (c := c) (d := d) (s := 2) (by norm_num)).congr fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [zTerm]
    · rw [zTerm, norm_mul, norm_natCast_cpow_of_pos hn]
      simp
  · intro s _ hs1
    simp only [zCont, riemannZeta_eq_inv_sub_add hs1]
    ring
  · intro s hs
    exact ((differentiableOn_eProd s hs).mul (differentiableAt_nuFac c hs).differentiableWithinAt).mul
      (differentiableAt_deltaFac c d hs).differentiableWithinAt
  · intro s hs
    exact differentiable_riemannZeta₀.differentiableAt.differentiableWithinAt.mul
      (((differentiableOn_eProd s hs).mul
        (differentiableAt_nuFac c hs).differentiableWithinAt).mul
        (differentiableAt_deltaFac c d hs).differentiableWithinAt)
  · obtain ⟨K, hK, hKb⟩ := norm_zCont_le hε
    refine ⟨4 * K * (c : ℝ) ^ ε * (d : ℝ) ^ ε, fun s h1 h2 h3 ↦ ?_⟩
    have hs1 : s ≠ 1 := fun h ↦ by rw [h] at h3; simp at h3; linarith
    have hn1 : ‖s - 1‖⁻¹ ≤ 1 := by
      have : 1 ≤ ‖s - 1‖ := le_trans h3 (by simpa using abs_im_le_norm (s - 1))
      exact inv_le_one_of_one_le₀ this
    have hn2 : ‖s‖ ≤ 2 + |s.im| := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos (by linarith)] at this; linarith
    have hcd : 0 ≤ (c : ℝ) ^ ε * (d : ℝ) ^ ε := by positivity
    calc ‖zCont c d s‖ ≤ K * (‖s - 1‖⁻¹ + 1 + ‖s‖) * (c : ℝ) ^ ε * (d : ℝ) ^ ε :=
          hKb c d hc hd s h1 hs1
      _ = K * (‖s - 1‖⁻¹ + 1 + ‖s‖) * ((c : ℝ) ^ ε * (d : ℝ) ^ ε) := by ring
      _ ≤ K * (4 * (1 + |s.im|)) * ((c : ℝ) ^ ε * (d : ℝ) ^ ε) := by
          gcongr; linarith [abs_nonneg s.im]
      _ = 4 * K * (c : ℝ) ^ ε * (d : ℝ) ^ ε * (1 + |s.im|) := by ring
