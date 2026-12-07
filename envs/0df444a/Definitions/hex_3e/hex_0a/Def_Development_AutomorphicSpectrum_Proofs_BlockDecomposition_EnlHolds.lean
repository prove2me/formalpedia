-- Prove2me | Definitions.hex_3e.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnlHolds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnlHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:21:07.301493+00:00
-- url     : https://prove2.me/theorems/3e0a899a-4bd0-5896-8f3d-2feeed6aa86a
-- title:
--   Enl Holds
-- statement:
--   Definitions and structural lemmas for Enl Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnlHolds.lean

import Mathlib
import Definitions.hex_16.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_TTRANS
import Definitions.hex_2d.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBCBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt)
open scoped NumberField.AdeleRing ValuativeRel
namespace GlobalTheory.CompanionTheory.BaseChangeData
end GlobalTheory.CompanionTheory.BaseChangeData


