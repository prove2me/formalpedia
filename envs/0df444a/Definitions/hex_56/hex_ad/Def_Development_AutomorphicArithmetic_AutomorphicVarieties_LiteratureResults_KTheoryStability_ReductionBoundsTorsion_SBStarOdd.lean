-- Prove2me | Definitions.hex_56.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStarOdd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStarOdd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:06.129183+00:00
-- url     : https://prove2.me/theorems/56adcae8-b4dc-560a-9e07-5421223c12f3
-- title:
--   SBStar Odd
-- statement:
--   Definitions and structural lemmas for SBStar Odd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/SBStarOdd.lean

import Definitions.hex_ca.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB
def SWtOdd : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ), Even k →
    ∃ τ : InfinitePlace L → ∀ n : ℕ, Chn (Gm L n) (k + 1) →ₗ[ℝ] ℝ, (∀ w, WSys (𝓞 L) k 1 (τ w)) ∧
      ∀ (N : ℕ) (ω : Form (HS L N) (k + 1)), (∀ g, FInv ω g) →
        ∃ (c : InfinitePlace L → ℝ) (a : ℕ → ∀ n : ℕ, Chn (Gm L n) (k + 1) →ₗ[ℝ] ℝ),
          (∀ j ∈ Finset.Icc 2 (k + 1), WSys (𝓞 L) k j (a j)) ∧
          ∀ z : Chn (Gm L N) (k + 1), IsCyc z →
            ev (emb L N) (intP ω) (one L N) z = ∑ w, c w * τ w N z + ∑ j ∈ Finset.Icc 2 (k + 1), a j N z
def BStarOdd : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], IsTotallyComplex L → ∀ k : ℕ, Even k → k + 1 < nrComplexPlaces L →
    ∀ (l : ℕ) (hl : 0 < l) (n : ℕ), 2 * (k + 1) + 4 ≤ n →
      Module.rank ℤ (Submodule.span ℤ (Set.range fun x : grpH (Gm L n) (k + 1) => zSeq (𝓞 L) hl x k)) ≤
        nrComplexPlaces L
def SBStarOdd : Prop := SChain → SSep → SBridge → SStab → SSurj → SWtOdd → BStarOdd
end PositivityTheory.KB
end


