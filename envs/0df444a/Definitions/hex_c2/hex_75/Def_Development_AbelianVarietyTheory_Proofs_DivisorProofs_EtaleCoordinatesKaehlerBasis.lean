-- Prove2me | Definitions.hex_c2.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinatesKaehlerBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinatesKaehlerBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:59:01.119438+00:00
-- url     : https://prove2.me/theorems/c275bd2b-62b8-5d0b-b1f8-76c8ce32780a
-- title:
--   Etale Coordinates Kaehler Basis
-- statement:
--   Definitions and structural lemmas for Etale Coordinates Kaehler Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoordinatesKaehlerBasis.lean

import Mathlib
import Definitions.hex_9a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGeneratorsResidueBasis
import Definitions.hex_3d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ChainRuleAndJacobianCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Polynomial
namespace GlobalTheory.EtaleCoordSpread
open KaehlerDifferential TensorProduct
end GlobalTheory.EtaleCoordSpread


