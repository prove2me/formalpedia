-- Prove2me | Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
-- name    : Young_Hybrid_Prop53Chars
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:54:32.273489+00:00
-- url     : https://prove2.me/theorems/87f845a8-b0e3-559f-9608-8032f5826f0f
-- title:
--   Young hybrid large sieve: Prop53Chars definitions
-- statement:
--   Definitions for module `Prop53Chars` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.castChar`: Transport of a character along an equality of levels.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Chars.lean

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
# The characters of `S_{≤Y}` (blueprint, Prop. 5.3, first step)

Write `q = r_k q'` with `r_k = kPart q k` and `q' = kCompl q k`. By CRT each `ψ mod qk` is `θχ`
with `θ mod r_k k` and `χ mod q'`, and `χ` is the lift of a unique primitive `χ*` mod a divisor
`q'* ∣ q'`. The size of `ψ` is `charSize ψ = q'* r_k`.

* `gcd_conductor_prodChar`: `(cond(θχ), q') = cond χ` when the levels are coprime.
* `charSize_eq`: `charSize (θχ) = cond χ · r_k`.
* `sum_small_eq`: `∑_{ψ mod qk, size ≤ Y} F(ψ) = ∑_θ ∑_{q'* ∣ q'} ∑*_{χ* mod q'*} 1[q'* r_k ≤ Y] F(θ χ*)`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid













/-- Transport of a character along an equality of levels. -/
noncomputable def castChar {m n : ℕ} (h : m = n) (ψ : DirichletCharacter ℂ m) :
    DirichletCharacter ℂ n := h ▸ ψ















end Young.Hybrid


