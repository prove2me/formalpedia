-- Prove2me | solution 1 for Young.Hybrid.mem_pairs_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:48:11.837401+00:00
-- url     : https://prove2.me/submissions/96a1df89-0be2-4c84-bfd9-92137a663bcf

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Reduced pairs in the shifted part of `O₊` (blueprint, Prop. 5.5, Step 8)

In the Möbius expansion the pairs satisfy `g₁e₁ ∣ a₁, a₂` and `g₂e₂ ∣ b₁, b₂`. Writing
`x = (g₁u₁, g₂u₂)`, `y = (g₁v₁, g₂v₂)` with reduced pairs `u, v ∈ pairs(N/(g₁g₂))`
(`sum_pairs_div_eq`), the cross terms become `m₁ = u₁v₂`, `m₂ = v₁u₂`, exactly the cross terms of
the pairs `u, v`. The integrand `H_∞` is then a sum of bilinear forms in the reduced coefficients
`A_u = 1[e₁ ∣ u₁, e₂ ∣ u₂, (g₁u₁, g₂u₂) ∈ pairs N] α_{(g₁u₁, g₂u₂)}` (`hTot_eq_reduced`).
-/

open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid





















end Young.Hybrid



open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

theorem solution {N : ℝ} {x : ℕ × ℕ} :
    x ∈ pairs N ↔ (1 ≤ x.1 ∧ x.1 ≤ ⌊N⌋₊) ∧ (1 ≤ x.2 ∧ x.2 ≤ ⌊N⌋₊) ∧ Nat.Coprime x.1 x.2 ∧
      N / 2 < ((x.1 * x.2 : ℕ) : ℝ) ∧ ((x.1 * x.2 : ℕ) : ℝ) ≤ N := by
  unfold pairs
  rw [mem_filter, mem_product, mem_Icc, mem_Icc]
  tauto
