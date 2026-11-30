-- Prove2me | Definitions.hex_4e.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriIndexFinite
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriIndexFinite
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:28:16.651235+00:00
-- url     : https://prove2.me/theorems/4e836c84-2e1a-5541-9296-5860eb721e09
-- title:
--   Unitary Iwahori Index Finite
-- statement:
--   Definitions and structural lemmas for Unitary Iwahori Index Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwahoriIndexFinite.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
namespace GlobalTheory.CompanionTheory.SatPow
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.CompanionTheory.SatPow
end


