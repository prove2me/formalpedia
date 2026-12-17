-- Prove2me | Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
-- name    : Young_Hybrid_DualSum
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:11:27.816964+00:00
-- url     : https://prove2.me/theorems/d86e4251-7948-5ff0-af2c-44a204decc42
-- title:
--   Young hybrid large sieve: DualSum definitions
-- statement:
--   Definitions for module `DualSum` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.CopPair`: Coprime pairs $(a, b) = (i.1 + 1, i.2 + 1)$.
--   - `Young.Hybrid.gcd_pos_succ`
--   - `Young.Hybrid.div_gcd_pos_left`
--   - `Young.Hybrid.div_gcd_pos_right`
--   - `Young.Hybrid.gcdEquiv`: $(g, (a, b)) \mapsto  (g a, g b)$, a bijection onto all pairs.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualSum.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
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

/-- Coprime pairs `(a, b) = (i.1 + 1, i.2 + 1)`. -/
abbrev CopPair : Type := {i : ℕ × ℕ // Nat.Coprime (i.1 + 1) (i.2 + 1)}

theorem gcd_pos_succ (m n : ℕ) : 0 < Nat.gcd (m + 1) (n + 1) :=
  Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)

theorem div_gcd_pos_left (m n : ℕ) : 0 < (m + 1) / Nat.gcd (m + 1) (n + 1) :=
  Nat.div_pos (Nat.gcd_le_left _ (Nat.succ_pos _)) (gcd_pos_succ m n)

theorem div_gcd_pos_right (m n : ℕ) : 0 < (n + 1) / Nat.gcd (m + 1) (n + 1) :=
  Nat.div_pos (Nat.gcd_le_right _ (Nat.succ_pos _)) (gcd_pos_succ m n)

/-- `(g, (a, b)) ↦ (g a, g b)`, a bijection onto all pairs. -/
def gcdEquiv : ℕ × CopPair ≃ ℕ × ℕ where
  toFun p := ((p.1 + 1) * (p.2.1.1 + 1) - 1, (p.1 + 1) * (p.2.1.2 + 1) - 1)
  invFun i := (Nat.gcd (i.1 + 1) (i.2 + 1) - 1,
    ⟨((i.1 + 1) / Nat.gcd (i.1 + 1) (i.2 + 1) - 1, (i.2 + 1) / Nat.gcd (i.1 + 1) (i.2 + 1) - 1), by
      simp only
      rw [Nat.sub_add_cancel (div_gcd_pos_left _ _), Nat.sub_add_cancel (div_gcd_pos_right _ _)]
      exact Nat.coprime_div_gcd_div_gcd (gcd_pos_succ _ _)⟩)
  left_inv p := by
    obtain ⟨g, ⟨⟨a, b⟩, hc⟩⟩ := p
    have ha : 1 ≤ (g + 1) * (a + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hb : 1 ≤ (g + 1) * (b + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hg : Nat.gcd ((g + 1) * (a + 1)) ((g + 1) * (b + 1)) = g + 1 := by
      rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hc, mul_one]
    simp only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, hg,
      Nat.mul_div_cancel_left _ (Nat.succ_pos g), Nat.add_sub_cancel]
  right_inv i := by
    obtain ⟨m, n⟩ := i
    simp only [Nat.sub_add_cancel (gcd_pos_succ m n), Nat.sub_add_cancel (div_gcd_pos_left m n),
      Nat.sub_add_cancel (div_gcd_pos_right m n), Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), Nat.add_sub_cancel]



















end Young.Hybrid


