-- Prove2me | Definitions.hex_1c.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactOperatorRepOpRcuspZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactOperatorRepOpRcuspZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:17:26.430056+00:00
-- url     : https://prove2.me/theorems/1c070309-e5c2-567b-b761-67d1878a9943
-- title:
--   Is Compact Operator Rep Op Rcusp Zero
-- statement:
--   Definitions and structural lemmas for Is Compact Operator Rep Op Rcusp Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactOperatorRepOpRcuspZero.lean

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
namespace GlobalTheory.CompanionTheory.CuspRank
end GlobalTheory.CompanionTheory.CuspRank


