-- Prove2me | Definitions.hex_64.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationAdicClosed
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationAdicClosed
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:00:37.909589+00:00
-- url     : https://prove2.me/theorems/64c5ba63-4d1e-5a48-a50e-7364fb70ee26
-- title:
--   Lattice Filtration Adic Closed
-- statement:
--   Definitions and structural lemmas for Lattice Filtration Adic Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFiltrationAdicClosed.lean

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_7b.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationLTorsionFreeStatement
import Definitions.hex_01.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSumStatement
import Definitions.hex_56.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationComapSpanPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.LatAdicClosedB
section
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
noncomputable def q (l M i : ℕ) : ℚ := (i.factorial : ℚ)⁻¹ * (((l : ℚ) ^ M)⁻¹) ^ i
def S (j : ℕ) : AddSubgroup B :=
  AddSubgroup.closure {b | ∃ (w : W) (i : ℕ), j ≤ i ∧ b = f w * Lat.dpE f ξ l M i}
end
end GlobalTheory.CompanionTheory.LatAdicClosedB


