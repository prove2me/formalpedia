-- Prove2me | Definitions.hex_6b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionalSideGrowthStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionalSideGrowthStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:36:36.959669+00:00
-- url     : https://prove2.me/theorems/6bb370e1-33e3-510b-8cc9-d9f83fad50cf
-- title:
--   Bessel Functional Side Growth Statement
-- statement:
--   Definitions and structural lemmas for Bessel Functional Side Growth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselFunctionalSideGrowthStatement.lean

import Mathlib
import Definitions.hex_15.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionalSideGrowth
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


