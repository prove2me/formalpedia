-- Prove2me | Definitions.hex_54.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SatSplit
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SatSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:21:36.962101+00:00
-- url     : https://prove2.me/theorems/547e7c71-795c-5af5-872f-f13d83364873
-- title:
--   Sat Split
-- statement:
--   Definitions and structural lemmas for Sat Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SatSplit.lean

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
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
open NumberField IsDedekindDomain Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.SatSplitAt
end GlobalTheory.CompanionTheory.SatSplitAt
end


