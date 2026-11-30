-- Prove2me | Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalityOfLatticeCharacter
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalityOfLatticeCharacter
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T15:50:41.134272+00:00
-- url     : https://prove2.me/theorems/92fb5fbe-934a-50fb-a297-7d2ed3cfc570
-- title:
--   Orthogonality Of Lattice Character
-- statement:
--   Definitions and structural lemmas for Orthogonality Of Lattice Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalityOfLatticeCharacter.lean

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.JacquetShalikaLocal
open MeasureTheory ValuativeRel
namespace GlobalTheory.CompanionTheory.SatakeBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end GlobalTheory.CompanionTheory.SatakeBound


