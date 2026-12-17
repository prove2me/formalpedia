-- Prove2me | Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
-- name    : Young_Hybrid_Prop53Expand
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:56:55.216486+00:00
-- url     : https://prove2.me/theorems/b0f89aff-64cf-5ed9-ac34-53a3b284c7a3
-- title:
--   Young hybrid large sieve: Prop53Expand definitions
-- statement:
--   Definitions for module `Prop53Expand` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.smallTerm`: The $(q, \chi *, x, y)$ term of $S_{\le Y}$, without the $t$-factor.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Expand.lean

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
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# `S_{≤Y}` expanded (blueprint, Prop. 5.3)

`smoothGP_small_eq`: the integrand of `S_{≤Y}` as a sum over moduli `q`, primitive `χ*` mod
`q'* ∣ q'` with `q'* r_k ≤ Y`, and pairs `x, y`:
`Σ_q Σ_{χ*} Σ_{x,y} w(q/Q) (qk/φ(q')) 1[orth mod r_k k] α_x χ(x₁)\bar χ(x₂) \bar{α_y χ(y₁) \bar χ(y₂)} · w(|t|/T) e^{it log(x₁y₂/(y₁x₂))}`,
where `χ` is `χ*` lifted to level `q'`. The weight `qk/φ(qk)` and the `θ`-orthogonality factor
`φ(r_k k)` combine to `qk/φ(q')`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid

open scoped Classical in
/-- The `(q, χ*, x, y)` term of `S_{≤Y}`, without the `t`-factor. -/
noncomputable def smallTerm (w : YWeight) (Q : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ) (q : ℕ)
    (x : Σ j : ℕ, DirichletCharacter ℂ j) (u v : ℕ × ℕ) : ℂ :=
  (w.w (q / Q) : ℂ) * (((q * k : ℕ) : ℂ) / ((kCompl q k).totient : ℂ)) *
    (if orthCond (kPart q k * k) u v then
      α u * (liftChar (kCompl q k) x u.1 * conj (liftChar (kCompl q k) x u.2)) *
        conj (α v * (liftChar (kCompl q k) x v.1 * conj (liftChar (kCompl q k) x v.2)))
    else 0)











end Young.Hybrid


