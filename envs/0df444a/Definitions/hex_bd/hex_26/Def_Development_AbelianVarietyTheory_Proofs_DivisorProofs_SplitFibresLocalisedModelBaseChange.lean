-- Prove2me | Definitions.hex_bd.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitFibresLocalisedModelBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitFibresLocalisedModelBaseChange
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T16:27:12.911576+00:00
-- url     : https://prove2.me/theorems/bd263480-49a5-5f95-9a5c-5a488d026744
-- title:
--   Split Fibres Localised Model Base Change
-- statement:
--   Definitions and structural lemmas for Split Fibres Localised Model Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitFibresLocalisedModelBaseChange.lean

import Mathlib
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KeyUnitModels.SplitLoc
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
open scoped CategoryTheory.Obj
end GlobalTheory.KeyUnitModels.SplitLoc


