-- Prove2me | Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterizationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterizationStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:38:57.25756+00:00
-- url     : https://prove2.me/theorems/703525f7-0668-455a-806a-7c5246acc5de
-- title:
--   Dual Lattice Local Characterization Statement
-- statement:
--   Definitions and structural lemmas for Dual Lattice Local Characterization Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DualLatticeLocalCharacterizationStatement.lean

import Mathlib
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct


