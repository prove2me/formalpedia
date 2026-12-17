-- Prove2me | Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
-- name    : Young_Hybrid_SInftyPrim
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:11:44.912676+00:00
-- url     : https://prove2.me/theorems/04fea524-250e-53c9-8ca7-ff18cb20be3d
-- title:
--   Young hybrid large sieve: SInftyPrim definitions
-- statement:
--   Definitions for module `SInftyPrim` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.wInf`: The modulus weight $W(r) = w(D/(krQ)) (D/kr) k$.
--   - `Young.Hybrid.indC`: $1[(m_2, \ell ) = 1, m_1 ≡ m_2 (mod \ell )]$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyPrim.lean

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
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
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

/-- The modulus weight `W(r) = w(D/(krQ)) (D/kr) k`. -/
noncomputable def wInf (w : YWeight) (Q D : ℝ) (k r : ℕ) : ℂ :=
  (w.w (D / (k * r) / Q) : ℂ) * ((D / (k * r) * k : ℝ) : ℂ)

/-- `1[(m₂, ℓ) = 1, m₁ ≡ m₂ (mod ℓ)]`. -/
noncomputable def indC (m₁ m₂ ℓ : ℕ) : ℂ :=
  if Nat.Coprime m₂ ℓ ∧ (m₁ : ZMod ℓ) = m₂ then 1 else 0





















end Young.Hybrid


