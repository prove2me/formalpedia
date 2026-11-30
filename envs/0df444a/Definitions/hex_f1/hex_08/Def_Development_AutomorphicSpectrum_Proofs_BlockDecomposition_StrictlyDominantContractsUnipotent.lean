-- Prove2me | Definitions.hex_f1.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictlyDominantContractsUnipotent
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictlyDominantContractsUnipotent
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T05:31:53.531432+00:00
-- url     : https://prove2.me/theorems/f108250d-4066-55d5-9a45-5d9c37996aa3
-- title:
--   Strictly Dominant Contracts Unipotent
-- statement:
--   Definitions and structural lemmas for Strictly Dominant Contracts Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrictlyDominantContractsUnipotent.lean

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc Topology Filter Matrix
namespace GlobalTheory.CompanionTheory.ExpandN
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.ExpandN


