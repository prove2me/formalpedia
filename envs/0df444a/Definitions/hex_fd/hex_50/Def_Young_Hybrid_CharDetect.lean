-- Prove2me | Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
-- name    : Young_Hybrid_CharDetect
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:52:58.786057+00:00
-- url     : https://prove2.me/theorems/fd501b6c-76b8-522f-9bf9-175b170aa5c6
-- title:
--   Young hybrid large sieve: CharDetect definitions
-- statement:
--   Definitions for module `CharDetect` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.primSigma`: The set of primitive characters at the divisors of $k$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/CharDetect.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Character detection and primitive reduction (blueprint, Prop. 5.5, Step 6)

After the divisor switch the modulus is `r = r₀ r₁` with `r₀ ∣ (k g)^∞` and `(r₁, k g) = 1`, and the
condition `r₁ ∣ m₁ − m₂` is detected by characters mod `r₁`. Each such character is induced by a
unique primitive character `χ*` mod a divisor `q' ∣ r₁`. This file proves the exact identities.

* `sum_char_eq_sum_primitive`: `∑_{θ mod k} G(θ) = ∑_{j ∣ k} ∑*_{ψ mod j} G(ψ lifted to k)`. The lift
  is a bijection from primitive characters at divisors of `k` onto all characters mod `k`.
* `sum_primitive_mul_conj`: character detection through primitive characters,
  `∑_{j ∣ r} ∑*_{ψ mod j} 1[(m₁m₂, r) = 1] ψ(m₁) \bar ψ(m₂) = φ(r) 1[(m₂, r) = 1, m₁ ≡ m₂ (r)]`.
* `kPart_mul_kCompl'` and friends: `r = r_k · r'` with `r_k ∣ k^∞` and `(r', k) = 1`, here used
  with `k g` in place of `k`, and with `q'` for the split `r₁ = q' s₁ s₂`.
* `liftChar_apply_eq`: `χ(m) = χ*(m) 1[(m, s₂) = 1]`, where `s₂` is the part of `r₁/q'` coprime
  to `q'`.
* `totient_split`: `φ(q' s₁ s₂) = φ(q') s₁ φ(s₂)`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid

/-! ### Primitive characters at divisors parametrize all characters -/



open scoped Classical in
/-- The set of primitive characters at the divisors of `k`. -/
noncomputable def primSigma (k : ℕ) : Finset (Σ j : ℕ, DirichletCharacter ℂ j) :=
  k.divisors.sigma fun j ↦ (univ : Finset (DirichletCharacter ℂ j)).filter (·.IsPrimitive)











/-! ### Smooth and coprime parts -/















end Young.Hybrid


