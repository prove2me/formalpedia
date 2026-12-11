-- Prove2me | Definitions.hex_e6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroLevelReadAsReferenceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroLevelReadAsReferenceStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T22:13:10.339371+00:00
-- url     : https://prove2.me/theorems/e623f0fb-3a3e-595b-ade5-7ea1db50dc1a
-- title:
--   Step Zero Level Read As Reference Statement
-- statement:
--   Definitions and structural lemmas for Step Zero Level Read As Reference Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepZeroLevelReadAsReferenceStatement.lean

import Mathlib
import Definitions.hex_d4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroLevelReadAsReference
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


