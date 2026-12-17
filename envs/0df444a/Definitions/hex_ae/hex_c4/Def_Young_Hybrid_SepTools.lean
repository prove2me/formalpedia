-- Prove2me | Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
-- name    : Young_Hybrid_SepTools
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:45:55.482278+00:00
-- url     : https://prove2.me/theorems/aec472a1-22d0-5365-b28e-167804504271
-- title:
--   Young hybrid large sieve: SepTools definitions
-- statement:
--   Definitions for module `SepTools` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.charPowHom`: $n \mapsto  \chi (n) n^{-w}$ as a monoid hom on $(\mathbb N, \cdot )$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SepTools.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Tools for separating the dual factor (Theorem 1.5, stage E2)

* `eulerFac_inv_eq_tsum`: `E(w)⁻¹ = Σ_{m ∈ ⟨pf M⟩} χ*(m) m^{-w}` (`Re w > 0`), the `d`-expansion of
  the reciprocal Euler factors, by Mathlib's finite Euler product over `factoredNumbers`.
* `tsum_factored_rpow`: `Σ_{m ∈ ⟨s⟩} m^{-σ} = ∏_{p ∈ s} (1 - p^{-σ})⁻¹`.
-/

open Complex Finset

namespace Young.Hybrid

/-- `n ↦ χ(n) n^{-w}` as a monoid hom on `(ℕ, ·)`. -/
noncomputable def charPowHom {q : ℕ} (χ : DirichletCharacter ℂ q) (w : ℂ) : ℕ →* ℂ where
  toFun n := χ n * (n : ℂ) ^ (-w)
  map_one' := by simp
  map_mul' m n := by
    simp only [Nat.cast_mul, map_mul]
    rw [natCast_mul_natCast_cpow]
    ring









end Young.Hybrid


