-- Prove2me | Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
-- name    : Young_Hybrid_DualShift
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:26:39.864928+00:00
-- url     : https://prove2.me/theorems/9f8c6dd0-27fc-556d-a72a-9fa800a90565
-- title:
--   Young hybrid large sieve: DualShift definitions
-- statement:
--   Definitions for module `DualShift` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.lowerHP`: The half-plane $Re s < 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualShift.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Shifting the dual weight past `s = 1/2` (Theorem 1.5, stage E)

The dual weight `∫_{(-ε)} w̃(s) D(s) x^{s-1}` is moved to `Re s = 1 - ε`. The only pole crossed
is that of `L(2 - 2s, χ₀)` at `s = 1/2`, and since `R(1/2, u) = 1` and `γ_{1/2}(u) = 1` its residue
is `w̃(1/2) (N/x)^{1/2} ∏_{p | M} (1 - 1/p) / 2`: exactly the elementary main term (`dual_shift`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid





/-- The half-plane `Re s < 1`. -/
def lowerHP : Set ℂ := {s | s.re < 1}















end Young.Hybrid


