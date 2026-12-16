-- Prove2me | Definitions.hex_09.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleIsUnitAtBadLevelPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleIsUnitAtBadLevelPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:44:37.944487+00:00
-- url     : https://prove2.me/theorems/0951df28-6ff9-532a-86ed-451a7491e7e3
-- title:
--   Theta Key Rule Is Unit At Bad Level Place
-- statement:
--   Definitions and structural lemmas for Theta Key Rule Is Unit At Bad Level Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeyRuleIsUnitAtBadLevelPlace.lean

import Mathlib
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_6d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodLevelMultipleSameAdelicPartStatement
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulipointLiftToFinerLevelCompleteDVRStatement
import Definitions.hex_66.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralFramedDataCompleteDVRExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KeyBadPrime
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LamT GlobalTheory.KeyFourth GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
end GlobalTheory.KeyBadPrime


