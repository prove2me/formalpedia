-- Prove2me | Definitions.hex_04.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicCompleteL
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicCompleteL
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:48:42.738442+00:00
-- url     : https://prove2.me/theorems/0423353b-4f77-57d9-a656-3959f92603f1
-- title:
--   Lattice Is Adic Complete L
-- statement:
--   Definitions and structural lemmas for Lattice Is Adic Complete L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicCompleteL.lean

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.LatCplB
structure LCS {N : Type} [AddCommGroup N] (c : ℕ) (G : AddSubgroup N) : Prop where
  hs : ∀ x ∈ G, (∀ n : ℕ, ∃ y ∈ G, x = (c ^ n) • y) → x = 0
  pc : ∀ s : ℕ → N, (∀ n, s n ∈ G) → (∀ n, ∃ y ∈ G, s (n + 1) - s n = (c ^ n) • y) →
    ∃ L ∈ G, ∀ n, ∃ y ∈ G, s n - L = (c ^ n) • y
section Conv
variable {R : Type} [CommRing R] (c : ℕ)
end Conv
section Concrete
open Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
noncomputable def qn (l M i : ℕ) : ℚ := ((i.factorial : ℚ))⁻¹ * (((l : ℚ) ^ M)⁻¹) ^ i
def T (k : ℕ) : Submodule W (A f ξ l M) := Submodule.span W (dpA f ξ l M '' {i | k ≤ i})
end Concrete
end GlobalTheory.CompanionTheory.LatCplB


