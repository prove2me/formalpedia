-- Prove2me | Definitions.hex_52.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyMomentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyMomentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:41.217159+00:00
-- url     : https://prove2.me/theorems/52793ff5-496e-574e-b37e-8cfdf6800275
-- title:
--   Family Setup Cayley Moment Statement
-- statement:
--   Definitions and structural lemmas for Family Setup Cayley Moment Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupCayleyMomentStatement.lean

import Mathlib
import Definitions.hex_e0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyMoment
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


