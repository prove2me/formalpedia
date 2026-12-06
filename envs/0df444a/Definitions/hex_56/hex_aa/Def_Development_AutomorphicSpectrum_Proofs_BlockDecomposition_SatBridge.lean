-- Prove2me | Definitions.hex_56.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SatBridge
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SatBridge
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:18:42.059882+00:00
-- url     : https://prove2.me/theorems/56aac2ce-e2a2-5f22-8f2f-799bdc96f67a
-- title:
--   Sat Bridge
-- statement:
--   Definitions and structural lemmas for Sat Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SatBridge.lean

import Mathlib
import Definitions.hex_45.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_SatakeSocle_SatBridge
import Definitions.hex_09.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatakeGLOfHasSatakeParametersPrincipalSeries
import Definitions.hex_62.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSatakeOfIsSatVecGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LFun
namespace GlobalTheory.CompanionTheory.SatakeBridge
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end GlobalTheory.CompanionTheory.SatakeBridge
end


