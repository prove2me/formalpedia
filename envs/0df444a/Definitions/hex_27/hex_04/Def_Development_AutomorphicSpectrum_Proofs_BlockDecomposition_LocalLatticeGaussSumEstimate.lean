-- Prove2me | Definitions.hex_27.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeGaussSumEstimate
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeGaussSumEstimate
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:53:18.694482+00:00
-- url     : https://prove2.me/theorems/27047bf2-c850-59e0-b874-ef32fb869f2f
-- title:
--   Local Lattice Gauss Sum Estimate
-- statement:
--   Definitions and structural lemmas for Local Lattice Gauss Sum Estimate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLatticeGaussSumEstimate.lean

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
noncomputable section
namespace GlobalTheory.CompanionTheory.AvgFree
section Gen
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
end Gen
end GlobalTheory.CompanionTheory.AvgFree


