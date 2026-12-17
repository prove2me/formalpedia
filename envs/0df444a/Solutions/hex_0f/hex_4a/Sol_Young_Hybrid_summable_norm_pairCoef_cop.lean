-- Prove2me | solution 1 for Young.Hybrid.summable_norm_pairCoef_cop
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:39:58.124505+00:00
-- url     : https://prove2.me/submissions/7048408c-5244-44b7-84e3-858c51015eca

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_4d.hex_3b.Thm_Young_Hybrid_natMul_cpow
import Theorems.hex_62.hex_c4.Thm_Young_Hybrid_norm_pairCoef_le
import Mathlib

/-!
# Factoring out the gcd in the dual sum (Theorem 1.5, stage E)

Writing `(m, n) = (g a, g b)` with `gcd(a, b) = 1`,
`L(w - iu, χ) L(w + iu, χ⁻¹) = L(2w, χ₀) Σ_{(a,b)=1} χ(a) \bar χ(b) (a/b)^{iu} (ab)^{-w}`,
since `χ(g) \bar χ(g) = 1_{(g, M) = 1}`. The pole of `L(2w, χ₀)` at `w = 1/2` produces the
dual polar term that matches the elementary main term.
-/

open Complex

namespace Young.Hybrid





























end Young.Hybrid



open Complex
open Young
open Young.Hybrid

theorem solution {M : ℕ} (χ : DirichletCharacter ℂ M) (u : ℝ) {w : ℂ}
    (hw : 1 < w.re) :
    Summable fun c : CopPair ↦ ‖pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-w)‖ := by
  have hb : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (-w.re) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  have h2 : Summable fun i : ℕ × ℕ ↦ (((i.1 + 1 : ℕ) : ℝ)) ^ (-w.re) * (((i.2 + 1 : ℕ) : ℝ)) ^ (-w.re) :=
    hb.mul_of_nonneg hb (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have h3 := h2.comp_injective (Subtype.val_injective (p := fun i : ℕ × ℕ ↦
    Nat.Coprime (i.1 + 1) (i.2 + 1)))
  refine h3.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun c ↦ ?_
  rw [norm_mul, natMul_cpow, norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos _),
    norm_natCast_cpow_of_pos (Nat.succ_pos _), neg_re]
  exact mul_le_of_le_one_left (by positivity) (norm_pairCoef_le χ u c.1)
