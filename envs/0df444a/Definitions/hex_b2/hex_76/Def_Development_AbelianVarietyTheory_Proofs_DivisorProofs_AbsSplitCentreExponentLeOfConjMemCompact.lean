-- Prove2me | Definitions.hex_b2.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsSplitCentreExponentLeOfConjMemCompact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsSplitCentreExponentLeOfConjMemCompact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T00:10:45.403856+00:00
-- url     : https://prove2.me/theorems/b276f476-7b88-5a3e-a5b9-b2c4337468bc
-- title:
--   Abs Split Centre Exponent Le Of Conj Mem Compact
-- statement:
--   Definitions and structural lemmas for Abs Split Centre Exponent Le Of Conj Mem Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsSplitCentreExponentLeOfConjMemCompact.lean

import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace MeasureTheory
noncomputable section
namespace GlobalTheory.CentralExponent
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele GlobalTheory.IdeleCovolume GlobalTheory.UnitaryBC
end GlobalTheory.CentralExponent


