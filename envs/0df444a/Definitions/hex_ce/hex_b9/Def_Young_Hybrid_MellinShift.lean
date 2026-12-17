-- Prove2me | Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
-- name    : Young_Hybrid_MellinShift
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:53:26.920825+00:00
-- url     : https://prove2.me/theorems/ceb94bcd-1686-59d4-8a32-ffda4f9fe755
-- title:
--   Young hybrid large sieve: MellinShift definitions
-- statement:
--   Definitions for module `MellinShift` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.wDer`: The $j$-th derivative of the weight, as a complex-valued function.
--   - `Young.Hybrid.mellinW`: The Mellin transform $w̃(s) = \int _0^\infty  w(u) u^{s-1} du$.
--   - `Young.Hybrid.mellinI`: $I_j(s) = \int _{1/8}^{4} u^{s+j-1} w^{(j)}(u) du$.
--   - `Young.Hybrid.lineTerm`: The $n$-th term of the interchanged sum on the line $Re s = 2$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/MellinShift.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The Mellin step of Proposition 5.3 (blueprint, stage 7)

For the smooth weight `w` (supported in `(1/4, 2)`), a Dirichlet series `Z(s) = Σ aₙ n^{-s}` with a
simple pole at `s = 1` (`Z = E/(s-1) + F` with `E`, `F` holomorphic on `Re s > 0`) and polynomial
growth on vertical lines, `mellin_shift` gives, for `X > 0` and `0 < ε < 1`,
`Σ aₙ w(n/X) = w̃(1) X E(1) + (1/2π) ∫ w̃(ε + it) X^{ε+it} Z(ε + it) dt`.

The ingredients are the decay `w̃(σ + it) ≪ (1 + |t|)^{-3}` (three integrations by parts,
`norm_mellinW_le`), Mellin inversion on `Re s = 2`, the interchange of sum and integral, and the
contour shift of stage 6. `mellin_shift_zCont` specialises it to `Z_{c,d}` of Lemma 5.1.
-/

open MeasureTheory Set Complex Filter Topology intervalIntegral

namespace Young.Hybrid

/-- The `j`-th derivative of the weight, as a complex-valued function. -/
noncomputable def wDer (w : YWeight) (j : ℕ) (u : ℝ) : ℂ := ((iteratedDeriv j w.w u : ℝ) : ℂ)









/-- The Mellin transform `w̃(s) = ∫₀^∞ w(u) u^{s-1} du`. -/
noncomputable def mellinW (w : YWeight) (s : ℂ) : ℂ := mellin (fun u ↦ (w.w u : ℂ)) s

/-- `I_j(s) = ∫_{1/8}^{4} u^{s+j-1} w^{(j)}(u) du`. -/
noncomputable def mellinI (w : YWeight) (j : ℕ) (s : ℂ) : ℂ :=
  ∫ u in (1 / 8 : ℝ)..4, (u : ℂ) ^ (s + j - 1) * wDer w j u































/-- The `n`-th term of the interchanged sum on the line `Re s = 2`. -/
noncomputable def lineTerm (w : YWeight) (X : ℝ) (a : ℕ → ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  a n * (n : ℂ) ^ (-((2 : ℝ) + y * I)) *
    (1 / (2 * Real.pi) * ((X : ℂ) ^ ((2 : ℝ) + y * I) * mellinW w ((2 : ℝ) + y * I)))

















end Young.Hybrid


