-- Prove2me | solution 1 for Young.Hybrid.char_eq_indC
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:47:00.444961+00:00
-- url     : https://prove2.me/submissions/0d561f08-297f-4bfc-9943-0d640df24b1a

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_5f.hex_60.Thm_Young_Hybrid_sum_char_mul_conj
import Mathlib

/-!
# Primitive reduction of the `r`-sum in `O₊` (blueprint, Prop. 5.5, Steps 6–7)

For one pair `m₁ > m₂` (with `D = m₁ − m₂`) the detected `r`-sum of `O₊` is
`∑_r φ(dkr)⁻¹ ∑_{χ mod dkr} χ(m₁) \bar χ(m₂) W(r)`, `W(r) = w(D/(krQ)) (D/kr) k`.

Write `K = kg`, `r = r₀ r₁` with `r₀ = r_K` `K`-smooth and `(r₁, K) = 1`. Then
* the character sum factors as `1[dkr₀] · 1[r₁]` (`charSum_split`), where
  `1[ℓ] = 1[(m₂, ℓ) = 1, m₁ ≡ m₂ (ℓ)]` (`indC`);
* `1[r₁]` is detected by the primitive characters `χ*` of conductor `c ∣ r₁` (`indC_eq_prim`);
* for fixed `r₀` and `χ*`, the sum over `r₁ = cs` is the `Z_{c, KM}` series with the dual
  weight, `M = m₁m₂` (`sum_r_eq_tsum`).

The result is `sum_r_prim_eq`.
-/

open Finset ArithmeticFunction
open scoped ComplexConjugate

namespace Young.Hybrid





theorem totient_ne_zero_complex {n : ℕ} (hn : n ≠ 0) : (n.totient : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)).ne'



















end Young.Hybrid



open Finset ArithmeticFunction
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem solution {ℓ : ℕ} (hℓ : ℓ ≠ 0) (m₁ m₂ : ℕ) :
    (ℓ.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ ℓ, χ m₁ * conj (χ m₂) = indC m₁ m₂ ℓ := by
  have : NeZero ℓ := ⟨hℓ⟩
  rw [sum_char_mul_conj]
  unfold indC
  split_ifs
  · exact inv_mul_cancel₀ (totient_ne_zero_complex hℓ)
  · exact mul_zero _
