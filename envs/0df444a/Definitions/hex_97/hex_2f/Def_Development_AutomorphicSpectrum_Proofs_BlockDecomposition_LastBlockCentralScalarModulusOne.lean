-- Prove2me | Definitions.hex_97.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastBlockCentralScalarModulusOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastBlockCentralScalarModulusOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T05:21:29.391128+00:00
-- url     : https://prove2.me/theorems/972fd366-0ce2-5943-b648-83c1b1c0099b
-- title:
--   Last Block Central Scalar Modulus One
-- statement:
--   Definitions and structural lemmas for Last Block Central Scalar Modulus One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LastBlockCentralScalarModulusOne.lean

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
namespace GlobalTheory.CompanionTheory.ZjScalar
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.ZjScalar


