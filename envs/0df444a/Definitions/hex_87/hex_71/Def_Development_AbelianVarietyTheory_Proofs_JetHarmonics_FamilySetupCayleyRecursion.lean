-- Prove2me | Definitions.hex_87.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyRecursion
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyRecursion
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:57.631148+00:00
-- url     : https://prove2.me/theorems/87712324-c967-5d3d-999b-8ee9f478fe79
-- title:
--   Family Setup Cayley Recursion
-- statement:
--   Definitions and structural lemmas for Family Setup Cayley Recursion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupCayleyRecursion.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_52.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyMomentStatement
import Definitions.hex_9a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowthStatement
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
namespace GlobalTheory.Moment
end GlobalTheory.Moment


