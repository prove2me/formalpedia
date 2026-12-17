-- Prove2me | solution 1 for Young.Hybrid.pairCoef_gcdEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:33:05.378596+00:00
-- url     : https://prove2.me/submissions/8cde1356-1fa9-4be1-bcf5-ab1b17d4d150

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











theorem gcdEquiv_fst (g : ℕ) (c : CopPair) : (gcdEquiv (g, c)).1 + 1 = (g + 1) * (c.1.1 + 1) :=
  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))

theorem gcdEquiv_snd (g : ℕ) (c : CopPair) : (gcdEquiv (g, c)).2 + 1 = (g + 1) * (c.1.2 + 1) :=
  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))

theorem char_mul_inv_eq_copInd {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (g : ℕ) :
    χ ((g + 1 : ℕ) : ZMod M) * χ⁻¹ ((g + 1 : ℕ) : ZMod M) = copInd M g := by
  have h : χ ((g + 1 : ℕ) : ZMod M) * χ⁻¹ ((g + 1 : ℕ) : ZMod M) =
      (χ * χ⁻¹) ((g + 1 : ℕ) : ZMod M) := by rw [MulChar.coeToFun_mul]; rfl
  rw [h, mul_inv_cancel, copInd]
  by_cases hu : IsUnit ((g + 1 : ℕ) : ZMod M)
  · rw [MulChar.one_apply hu, if_pos ((ZMod.isUnit_iff_coprime _ _).1 hu)]
  · rw [MulChar.map_nonunit _ hu, if_neg fun h ↦ hu ((ZMod.isUnit_iff_coprime _ _).2 h)]













end Young.Hybrid



open Complex
open Young
open Young.Hybrid

/-- The term of the double series at `(g a, g b)` factors. -/
theorem solution {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (u : ℝ) (w : ℂ)
    (g : ℕ) (c : CopPair) :
    pairCoef χ u (gcdEquiv (g, c)) *
        ((((gcdEquiv (g, c)).1 + 1) * ((gcdEquiv (g, c)).2 + 1) : ℕ) : ℂ) ^ (-w) =
      (copInd M g * (((g + 1) * (g + 1) : ℕ) : ℂ) ^ (-w)) *
        (pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-w)) := by
  unfold pairCoef
  rw [gcdEquiv_fst, gcdEquiv_snd, ← char_mul_inv_eq_copInd χ g]
  have hg : ((g + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have e1 : ((g + 1) * (c.1.1 + 1) * ((g + 1) * (c.1.2 + 1)) : ℕ) =
      (g + 1) * (g + 1) * ((c.1.1 + 1) * (c.1.2 + 1)) := by ring
  rw [e1]
  simp only [natMul_cpow]
  simp only [Nat.cast_mul, map_mul]
  have hc : ((g + 1 : ℕ) : ℂ) ^ ((u : ℂ) * I) * ((g + 1 : ℕ) : ℂ) ^ (-((u : ℂ) * I)) = 1 := by
    rw [← cpow_add _ _ hg, add_neg_cancel, cpow_zero]
  push_cast at hc ⊢
  linear_combination (χ ((g : ZMod M) + 1) * χ ((c.1.1 : ZMod M) + 1) * χ⁻¹ ((g : ZMod M) + 1) *
    χ⁻¹ ((c.1.2 : ZMod M) + 1) * ((c.1.1 : ℂ) + 1) ^ ((u : ℂ) * I) *
    ((c.1.2 : ℂ) + 1) ^ (-((u : ℂ) * I)) * ((g : ℂ) + 1) ^ (-w) * ((g : ℂ) + 1) ^ (-w) *
    ((c.1.1 : ℂ) + 1) ^ (-w) * ((c.1.2 : ℂ) + 1) ^ (-w)) * hc
