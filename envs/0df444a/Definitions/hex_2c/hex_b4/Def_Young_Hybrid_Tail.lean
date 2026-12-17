-- Prove2me | Definitions.hex_2c.hex_b4.Def_Young_Hybrid_Tail
-- name    : Young_Hybrid_Tail
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:24:33.306887+00:00
-- url     : https://prove2.me/theorems/2cb4ce93-5788-50ec-a1d5-4d8eff5b2d59
-- title:
--   Young hybrid large sieve: Tail definitions
-- statement:
--   Definitions for module `Tail` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.mainPair`: The elementary main term of a pair.
--   - `Young.Hybrid.tailPiece`: A $(t_1, t_2)$-piece of the tail.
--   - `Young.Hybrid.tailPair`: The tail of a pair kernel.
--   - `Young.Hybrid.zXc`: $Z = Σ_c x_c^{-3/2}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Tail.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_8d.hex_5f.Def_Young_Hybrid_E1Fam
import Definitions.hex_67.hex_68.Def_Young_Hybrid_E2Fam
import Definitions.hex_54.hex_ab.Def_Young_Hybrid_E2Help
import Definitions.hex_d3.hex_4e.Def_Young_Hybrid_E2Int
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f9.hex_77.Def_Young_Hybrid_SepCore
import Definitions.hex_a6.hex_fc.Def_Young_Hybrid_SepE2
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The tail of the pair-kernel split (Theorem 1.5, stage E2)

The tail `Σ_{t₁,t₂} c(t₁, t₂) Σ'_{x_c > Y_t} pairCoef W_{-ε}(x_c)` of `pairKernel_split` is
continuous in `u` (it is the pair kernel minus continuous pieces, `continuous_tailPair`), and each
`(t₁, t₂)`-piece is `≪ 4^{ω(M)} N^{-A} q^{1+2A} (1+|u|)^{1+2A} Y_t^{-(A-1/2)}` (`norm_tailPiece_le`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

/-! ### Continuity of the pair kernel -/







/-! ### The tail as a continuous function -/

/-- The elementary main term of a pair. -/
noncomputable def mainPair {M : ℕ} (χ : DirichletCharacter ℂ M) (u N Y : ℝ) : ℂ :=
  ∑ c ∈ copLe Y, pairCoef χ u c.1 *
    (gwM ((1 / 2 : ℝ) : ℂ) * (((N / xc c : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
      (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2)

/-- A `(t₁, t₂)`-piece of the tail. -/
noncomputable def tailPiece (q M : ℕ) [NeZero M] (hqM : q ∣ M) (ξ : DirichletCharacter ℂ q)
    (u N' ε Ys : ℝ) : ℂ :=
  ∑' c : CopPair, (if c ∈ copLe Ys then 0 else
    pairCoef (DirichletCharacter.changeLevel hqM ξ) u c.1 * dualW q M ξ u N' (-ε) (xc c))

/-- The tail of a pair kernel. -/
noncomputable def tailPair (q M : ℕ) [NeZero M] (hqM : q ∣ M) (ξ : DirichletCharacter ℂ q)
    (u N ε : ℝ) (Ys : Finset ℕ → Finset ℕ → ℝ) : ℂ :=
  ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
    mobCoef ξ u t₁ t₂ * tailPiece q M hqM ξ u (gN N t₁ t₂) ε (Ys t₁ t₂)





/-! ### The size of a tail piece -/



/-- `Z = Σ_c x_c^{-3/2}`. -/
noncomputable def zXc : ℝ := ∑' c : CopPair, ((xc c : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))





end Young.Hybrid


