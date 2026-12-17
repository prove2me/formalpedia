-- Prove2me | Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
-- name    : Young_Hybrid_WeightBil
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:37.214095+00:00
-- url     : https://prove2.me/theorems/4225db5c-7ae6-5f4f-a1c2-1a0dc2061bc2
-- title:
--   Young hybrid large sieve: WeightBil definitions
-- statement:
--   Definitions for module `WeightBil` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.wHatW`: $Ŵ(L) = \int  W(t) e^{itL} dt$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/WeightBil.lean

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
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The bilinear family bound for a general weight (blueprint, Prop. 5.5 Step 8)

`norm_family_le` handles the weight `w(|t|/T)`. In the shifted part of `S_∞` the separation
variable `τ` moves the weight to `w(|t − τ|/T)`, so here the weight is any continuous, compactly
supported `W ≥ 0`, with `Ŵ(L) = ∫ W(t) e^{itL} dt`. The bound is
`φ(ℓ) |Σ_χ κ_c Σ_{u,v} 1[orth] A_uχ \bar{A'_vχ} Ŵ(L(u, v))| ≤ K ∫ W(t) G(t) dt` with
`G = ½ (famG A + famG A')` (`norm_family_W_le`). The `τ`-average of the right side is then
estimated block by block (`ShiftT`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

/-- `Ŵ(L) = ∫ W(t) e^{itL} dt`. -/
noncomputable def wHatW (W : ℝ → ℝ) (L : ℝ) : ℂ :=
  ∫ t : ℝ, (W t : ℂ) * Complex.exp ((t * L : ℝ) * Complex.I)











end Young.Hybrid


