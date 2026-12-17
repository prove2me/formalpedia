-- Prove2me | Definitions.hex_8d.hex_5f.Def_Young_Hybrid_E1Fam
-- name    : Young_Hybrid_E1Fam
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:19:03.925187+00:00
-- url     : https://prove2.me/theorems/8d5f4193-d9d5-5ce2-9c83-b29bf0c2aba7
-- title:
--   Young hybrid large sieve: E1Fam definitions
-- statement:
--   Definitions for module `E1Fam` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.e1Line`: The $(s_1, s_2)$-piece of the polar terms of a pair kernel, over $c \in  C$.
--   - `Young.Hybrid.wHalf`: The $c$-weight of the polar terms: $(N'/x_c)^{1/2}$.
--   - `Young.Hybrid.sideP`: The side factor $\prod _{p | a} (1 - 1/p)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/E1Fam.lean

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
# The polar terms beyond the truncation, for a family of pairs (Theorem 1.5, stage E2)

The polar terms at `s = 1/2` of the pieces `N* < ab ≤ Y` of the pair-kernel split separate like the
shifted-line term, with `γ_{1/2} = 1` (`gammaFac_half'`), and satisfy the same kind of bilinear
bound (`e1_family_bound`).
-/

open Complex MeasureTheory Finset
open scoped ComplexConjugate FourierTransform ContDiff

namespace Young.Hybrid



variable {q M L₀ : ℕ}



/-- The `(s₁, s₂)`-piece of the polar terms of a pair kernel, over `c ∈ C`. -/
noncomputable def e1Line (q M : ℕ) [NeZero M] (hqM : q ∣ M) (ξ : DirichletCharacter ℂ q) (u N' : ℝ)
    (s₁ s₂ : Finset ℕ) (C : Finset CopPair) : ℂ :=
  mobCoef ξ u s₁ s₂ * ∑ c ∈ C, pairCoef (DirichletCharacter.changeLevel hqM ξ) u c.1 *
    polar0 M ξ u N' (xc c)

/-- The `c`-weight of the polar terms: `(N'/x_c)^{1/2}`. -/
noncomputable def wHalf (N' : ℝ) (c : CopPair) : ℂ := (((N' / xc c : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ))

/-- The side factor `∏_{p | a} (1 - 1/p)`. -/
noncomputable def sideP (n : ℕ) : ℂ := ∏ p ∈ n.primeFactors, (1 - (p : ℂ)⁻¹)












end Young.Hybrid


