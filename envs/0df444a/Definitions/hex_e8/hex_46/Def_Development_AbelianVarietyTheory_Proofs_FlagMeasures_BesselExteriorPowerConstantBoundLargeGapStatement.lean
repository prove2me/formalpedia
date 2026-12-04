-- Prove2me | Definitions.hex_e8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselExteriorPowerConstantBoundLargeGapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselExteriorPowerConstantBoundLargeGapStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:42:13.836483+00:00
-- url     : https://prove2.me/theorems/e846f42f-a59a-5289-ac16-119fe6831746
-- title:
--   Bessel Exterior Power Constant Bound Large Gap Statement
-- statement:
--   Definitions and structural lemmas for Bessel Exterior Power Constant Bound Large Gap Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselExteriorPowerConstantBoundLargeGapStatement.lean

import Mathlib
import Definitions.hex_c9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselExteriorPowerConstantBoundLargeGap
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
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


