-- Prove2me | Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
-- name    : Young_Hybrid_Prop53Bound
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:11:38.362826+00:00
-- url     : https://prove2.me/theorems/fc57cc6b-5abd-5cbe-aa50-d7c241e88ede
-- title:
--   Young hybrid large sieve: Prop53Bound definitions
-- statement:
--   Definitions for module `Prop53Bound` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.orthG`: The orthogonality integrand $Σ_\psi  |Σ A \lambda _{\psi ,t}|^2$.
--   - `Young.Hybrid.twist`: The $\chi $-twisted coefficients $A_x \chi (a) \bar \chi (b)$.
--   - `Young.Hybrid.primFam`: The primitive characters of modulus $q \in  moduli R \ell $, as one index set.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Bound.lean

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
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Bilinear orthogonality (blueprint, Prop. 5.3, bounding the shifted integral)

Once the `δ`-factor is separated (`DeltaSep`), each piece of the shifted integral `S'_{≤Y}` is a
bilinear form `Σ_{x, y} 1[orth] A_x \bar{B_y} W(log(x₁y₂/(y₁x₂)))` with coefficients `A` and `B`
that depend on one pair each. This file turns such a form back into sums of `|Σ A λ|²`:

* `sum_lam1_bilin`: polarized orthogonality,
  `Σ_{ψ mod m} (Σ A λ_{ψ,t}) \bar{(Σ B λ_{ψ,t})} = φ(m) Σ_{x, y} 1[orth] A_x \bar B_y e^{itL}`.
* `norm_orth_bilin_le`: hence `φ(m) |Σ 1[orth] A \bar B e^{itL}| ≤ ½ Σ_ψ (|Σ Aλ|² + |Σ Bλ|²)`.
* `integral_w_mul_le`: the weight `w(|t|/T)` lives on `T/4 < |t| < 2T`, which is covered by the
  three dyadic ranges of heights `T/2`, `T` and `2T`.
* `norm_orth_wHat_le`: the `t`-integrated form, `φ(m) |Σ 1[orth] A \bar B W| ≤ B_w Σ_{U} ∫_U G`
  with `G = ½ Σ_ψ (|Σ Aλ|² + |Σ Bλ|²)`.
* `lam1_twist`: a primitive `χ` absorbed into the coefficients turns `λ_ψ` into `λ_{χψ}`, the
  form summed in `youngSum`.
* `norm_family_le`: summed over the primitive `χ` of modulus `q ∈ moduli R ℓ`, with weights
  `|κ_q| ≤ K`, the bilinear forms are at most `K B_w Σ_{U ∈ {T/2, T, 2T}} ½(Δ-form of A +
  Δ-form of A')` at `(R, ℓ, U, N)`. This is the Cauchy–Schwarz step of Prop. 5.3: no gcd
  parametrisation is needed.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid









/-- The orthogonality integrand `Σ_ψ |Σ A λ_{ψ,t}|²`. -/
noncomputable def orthG (m : ℕ) (N : ℝ) (A : ℕ × ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ ψ : DirichletCharacter ℂ m, ‖∑ x ∈ pairs N, A x * lam1 ψ t x‖ ^ 2









/-- The `χ`-twisted coefficients `A_x χ(a) \bar χ(b)`. -/
noncomputable def twist (A : ℕ × ℕ → ℂ) (x : Σ j : ℕ, DirichletCharacter ℂ j) (u : ℕ × ℕ) : ℂ :=
  A u * (x.2 u.1 * conj (x.2 u.2))

open scoped Classical in
/-- The primitive characters of modulus `q ∈ moduli R ℓ`, as one index set. -/
noncomputable def primFam (R : ℝ) (ℓ : ℕ) : Finset (Σ j : ℕ, DirichletCharacter ℂ j) :=
  (moduli R ℓ).sigma fun q ↦ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)







end Young.Hybrid


