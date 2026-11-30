-- Prove2me | Definitions.hex_61.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsKill
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsKill
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:50:11.413673+00:00
-- url     : https://prove2.me/theorems/61142277-bf89-53f9-8fdf-fc1f72ce29c8
-- title:
--   Exists Kill
-- statement:
--   Definitions and structural lemmas for Exists Kill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsKill.lean

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_9c.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneTmulMemRangeIff
import Definitions.hex_e0.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPQ
import Definitions.hex_61.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PqLift
import Definitions.hex_ab.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusPowerSolutionLift
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectFrobeniusRootSolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
namespace GlobalTheory.CompanionTheory.BigStep
def gens {A : Type} [CommRing A] (𝓔 : Set (Set (MvPolynomial (Fin 3) A))) :
    Set (MvPolynomial (𝓔 × Fin 3) A) :=
  {f | ∃ (E : 𝓔) (q : MvPolynomial (Fin 3) A), q ∈ E.1 ∧
    f = MvPolynomial.rename (fun t => (E, t)) q}
end GlobalTheory.CompanionTheory.BigStep


