-- Prove2me | Definitions.hex_9a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowthStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowthStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:20:18.545184+00:00
-- url     : https://prove2.me/theorems/9ac3a252-3d43-5183-9fd5-497693af931e
-- title:
--   Family Setup Bessel Growth Statement
-- statement:
--   Definitions and structural lemmas for Family Setup Bessel Growth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupBesselGrowthStatement.lean

import Mathlib
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowth
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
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


