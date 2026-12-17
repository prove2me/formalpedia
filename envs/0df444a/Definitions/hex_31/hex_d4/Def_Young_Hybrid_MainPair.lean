-- Prove2me | Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
-- name    : Young_Hybrid_MainPair
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:37:00.113893+00:00
-- url     : https://prove2.me/theorems/31d4323d-3028-57cb-9682-7b0e6f9b4046
-- title:
--   Young hybrid large sieve: MainPair definitions
-- statement:
--   Definitions for module `MainPair` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.kap0`: The common residue kernel $\kappa _0(c, K) = \nu _c(1) \delta ^{(c)}_K(1) / \varphi (c)$.
--   - `Young.Hybrid.aSmall`: The per-pair weight of $S^{(0)}_{\le Y}$.
--   - `Young.Hybrid.rMain0`: $rMain$ with the prefactor $Q k w̃(1) P(1)$ removed.
--   - `Young.Hybrid.aInf`: The per-pair weight of the residue part of $O₊$, at the true gcds.
--   - `Young.Hybrid.offD`: The off-diagonal difference $Σ_{y_1x_2 < x_1y_2} \alpha \alpha W (a_small - a_\infty )$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/MainPair.lean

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
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The two residue terms as pair sums (blueprint, Section 5.5)

Both residue terms, `S^{(0)}_{≤Y}` (`smallPart … mainF`) and the residue part of `O₊`
(`mainInfF`), are written as `Q k w̃(1) P(1) Σ_{x,y} α_x \bar α_y W(log(a₁b₂/a₂b₁)) A(x, y)` with
explicit per-pair weights `aSmall` and `aInf`, built from the common kernel
`κ₀(c, K) = ν_c(1) δ^{(c)}_K(1) / φ(c)`.

* `mellinW_wDual_one`: `w̃^♯(1) = 2 w̃(1)`, so the prefactors `(Qk/2) w̃^♯(1)` and `Qk w̃(1)` agree.
* `smallPart_main_eq`: the pair form of `S^{(0)}_{≤Y}`.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid



/-- The common residue kernel `κ₀(c, K) = ν_c(1) δ^{(c)}_K(1) / φ(c)`. -/
noncomputable def kap0 (c K : ℕ) : ℂ := (c.totient : ℂ)⁻¹ * (nuFac c 1 * deltaFac c K 1)

open scoped Classical in
/-- The per-pair weight of `S^{(0)}_{≤Y}`. -/
noncomputable def aSmall (Q Y : ℝ) (k : ℕ) (u v : ℕ × ℕ) : ℂ :=
  ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q,
    if smallCond Y k r x u v then
      kap0 x.1 (k * (u.1 * u.2 * v.1 * v.2)) *
        ((x.2 u.1 * conj (x.2 u.2)) * conj (x.2 v.1 * conj (x.2 v.2)))
    else 0




section inf
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

open scoped Classical in
/-- `rMain` with the prefactor `Q k w̃(1) P(1)` removed. -/
noncomputable def rMain0 (Q : ℝ) (k g d B J m₁ m₂ : ℕ) : ℂ :=
  ∑ j ∈ range (J + 2), ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
    if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) ∧
        ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
      indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
        (omega0 (2 * ((m₁ - m₂ : ℕ) : ℝ) / 2 ^ j) : ℂ) * kap0 x.1 (k * g * (m₁ * m₂))
    else 0



/-- The per-pair weight of the residue part of `O₊`, at the true gcds. -/
noncomputable def aInf (Q : ℝ) (k B J : ℕ) (x y : ℕ × ℕ) : ℂ :=
  ∑ d ∈ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2).divisors, (μ d : ℂ) *
    rMain0 Q k (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) d B J
      (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)





end inf




















/-- The off-diagonal difference `Σ_{y₁x₂ < x₁y₂} ααW (a_small − a_∞)`. -/
noncomputable def offD (w : YWeight) (Q T N Y : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) : ℂ :=
  ∑ x ∈ pairs N, ∑ y ∈ pairs N,
    if y.1 * x.2 < x.1 * y.2 then
      α x * conj (α y) * wHat w T (logRatio x y) * (aSmall Q Y k x y - aInf Q k B J x y)
    else 0



end Young.Hybrid


