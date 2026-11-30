-- Prove2me | Definitions.hex_a0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyThroughDiscreteSeries
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyThroughDiscreteSeries
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T05:48:44.376663+00:00
-- url     : https://prove2.me/theorems/a077102d-44f3-4e89-8894-a28530dddf54
-- title:
--   Family Through Discrete Series
-- statement:
--   Definitions and structural lemmas for Family Through Discrete Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilyThroughDiscreteSeries.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_cd.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGapsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory
end GlobalTheory


