-- Prove2me | Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
-- name    : Young_Hybrid_Prop53Regroup
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:04:35.692275+00:00
-- url     : https://prove2.me/theorems/5e7c65fb-ccc6-5b8a-9900-642f9ba6c216
-- title:
--   Young hybrid large sieve: Prop53Regroup definitions
-- statement:
--   Definitions for module `Prop53Regroup` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.charPart`: The character part $\alpha _x \chi *(x_1)\bar \chi *(x_2) \bar{\alpha _y \chi *(y_1)\bar \chi *(y_2)}$.
--   - `Young.Hybrid.moduliSum`: The moduli sum $Σ_{q : r_k = r, c \mid  q', (q', g) = 1} w(q/Q) q'/\varphi (q')$.
--   - `Young.Hybrid.allPrim`: All primitive characters of conductor at most $B$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Regroup.lean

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
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# `S_{≤Y}` regrouped by `(q'*, r_k)` (blueprint, Prop. 5.3)

`sum_small_regroup`: in the expansion of `S_{≤Y}`, collect the moduli `q` with `r_k(q) = r` and
`q'* ∣ q'`. The `q`-dependence of each term is `w(q/Q) q'/φ(q') 1[(q', x₁x₂y₁y₂) = 1]`, so the
`q`-sum is `moduliSum`, which `sum_moduli_eq_shift` evaluates. What is left is
`r k · 1[orth mod rk] α_x χ*(x₁)\bar χ*(x₂) \bar{α_y χ*(y₁)\bar χ*(y₂)}`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid

/-- The character part `α_x χ*(x₁)\bar χ*(x₂) \bar{α_y χ*(y₁)\bar χ*(y₂)}`. -/
noncomputable def charPart (α : ℕ × ℕ → ℂ) (x : Σ j : ℕ, DirichletCharacter ℂ j)
    (u v : ℕ × ℕ) : ℂ :=
  α u * (x.2 u.1 * conj (x.2 u.2)) * conj (α v * (x.2 v.1 * conj (x.2 v.2)))

open scoped Classical in
/-- The moduli sum `Σ_{q : r_k = r, c ∣ q', (q', g) = 1} w(q/Q) q'/φ(q')`. -/
noncomputable def moduliSum (w : YWeight) (Q : ℝ) (k r c g : ℕ) : ℂ :=
  ∑ q ∈ moduliW Q, (if kPart q k = r ∧ c ∣ kCompl q k ∧ Nat.Coprime (kCompl q k) g then
    (w.w (q / Q) : ℂ) * ((kCompl q k : ℂ) / ((kCompl q k).totient : ℂ)) else 0)

open scoped Classical in
/-- All primitive characters of conductor at most `B`. -/
noncomputable def allPrim (B : ℕ) : Finset (Σ j : ℕ, DirichletCharacter ℂ j) :=
  (Icc 1 B).sigma fun j ↦ (univ : Finset (DirichletCharacter ℂ j)).filter (·.IsPrimitive)



















end Young.Hybrid


