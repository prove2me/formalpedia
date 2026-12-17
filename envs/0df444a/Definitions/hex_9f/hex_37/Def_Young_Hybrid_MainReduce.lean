-- Prove2me | Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
-- name    : Young_Hybrid_MainReduce
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:42.030483+00:00
-- url     : https://prove2.me/theorems/9f3777dd-752a-570b-9374-51a45d4eca59
-- title:
--   Young hybrid large sieve: MainReduce definitions
-- statement:
--   Definitions for module `MainReduce` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.hDw`: The weight of $𝒟$: $1[c d r_0 \le  Y] - 1[r_0 c \le  Y/g]$ (the cut of $S^{(0)}_{\infty ,1}$ is $Y/g$).
--   - `Young.Hybrid.RD`: The $𝒟$ weight $R_𝒟(g; m_1, m_2) = W(log m_1 - log m_2) 𝒲[h_𝒟]$.
--   - `Young.Hybrid.ROm`: The $S^{(0)}_{\infty ,2}$ weight.
--   - `Young.Hybrid.Rfar`: The far weight (zero unless $m_1 - m_2 > 2^{J_0(g)}$).
--   - `Young.Hybrid.Rsym`: The symmetrised non-$𝒟$ weight.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/MainReduce.lean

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
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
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
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Generic reduction of a pair sum to bilinear forms (blueprint, Section 5.5)

For any weight `R(g; m₁, m₂)`, the pair sum `Σ_{x,y} α_x \bar α_y R(g, m₁, m₂)` at the true gcds
`g = (x₁, y₁)(x₂, y₂)` is the Möbius combination over `(g₁, g₂, e₁, e₂)` of the bilinear forms
`Σ_{u,v ∈ pairs(N/(g₁g₂))} A_u \bar A_v R(g₁g₂, u₁v₂, v₁u₂)`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid













/-- The weight of `𝒟`: `1[c d r₀ ≤ Y] − 1[r₀ c ≤ Y/g]` (the cut of `S^{(0)}_{∞,1}` is `Y/g`). -/
noncomputable def hDw (Y : ℝ) (g d r c : ℕ) : ℂ :=
  (if ((c * (d * r) : ℕ) : ℝ) ≤ Y then 1 else 0) -
    (if ((r * c : ℕ) : ℝ) ≤ Y / g then 1 else 0)

/-- The `𝒟` weight `R_𝒟(g; m₁, m₂) = W(log m₁ − log m₂) 𝒲[h_𝒟]`. -/
noncomputable def RD (w : YWeight) (T Y : ℝ) (k B : ℕ) (g m₁ m₂ : ℕ) : ℂ :=
  wHat w T (Real.log m₁ - Real.log m₂) * wGen B k g m₁ m₂ (hDw Y g)

/-- The `S^{(0)}_{∞,2}` weight. -/
noncomputable def ROm (w : YWeight) (Q T Y : ℝ) (k B : ℕ) (J₀ : ℕ → ℕ) (g m₁ m₂ : ℕ) : ℂ :=
  if m₂ < m₁ then
    wHat w T (Real.log m₁ - Real.log m₂) *
      wGen B k g m₁ m₂ (fun _ r c ↦ hOm Q k (J₀ g) (m₁ - m₂) (Y / g) (r * c))
  else 0

/-- The far weight (zero unless `m₁ − m₂ > 2^{J₀(g)}`). -/
noncomputable def Rfar (w : YWeight) (Q T Y : ℝ) (k B J : ℕ) (J₀ : ℕ → ℕ) (g m₁ m₂ : ℕ) : ℂ :=
  if m₂ < m₁ then
    wHat w T (Real.log m₁ - Real.log m₂) *
      wGen B k g m₁ m₂ (fun _ r c ↦ (if ((r * c : ℕ) : ℝ) ≤ Y / g then 1 else 0) -
        hJ Q k J (m₁ - m₂) (r * c) - hOm Q k (J₀ g) (m₁ - m₂) (Y / g) (r * c))
  else 0

/-- The symmetrised non-`𝒟` weight. -/
noncomputable def Rsym (w : YWeight) (Q T Y : ℝ) (k B J : ℕ) (J₀ : ℕ → ℕ) (g m₁ m₂ : ℕ) : ℂ :=
  ROm w Q T Y k B J₀ g m₁ m₂ + Rfar w Q T Y k B J J₀ g m₁ m₂ +
    conj (ROm w Q T Y k B J₀ g m₂ m₁ + Rfar w Q T Y k B J J₀ g m₂ m₁)














end Young.Hybrid


