-- Prove2me | Definitions.hex_74.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeVolumeOrderData
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeVolumeOrderData
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:54:16.89952+00:00
-- url     : https://prove2.me/theorems/74c95c1f-e326-54a4-90b5-4d7915c9f028
-- title:
--   Local Lattice Volume Order Data
-- statement:
--   Definitions and structural lemmas for Local Lattice Volume Order Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLatticeVolumeOrderData.lean

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
namespace GlobalTheory.CompanionTheory.AvgFree
section Clopen
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace (R ⊗[F] E)] [IsTopologicalRing (R ⊗[F] E)]
end Clopen
end GlobalTheory.CompanionTheory.AvgFree


