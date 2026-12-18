-- Prove2me | Definitions.hex_8e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnExistsChainChartsKernelDataFormsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnExistsChainChartsKernelDataFormsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T23:41:21.456522+00:00
-- url     : https://prove2.me/theorems/8e9d36b0-5878-552f-9d8b-692e1a68e9e6
-- title:
--   True Column Exists Chain Charts Kernel Data Forms Statement
-- statement:
--   Definitions and structural lemmas for True Column Exists Chain Charts Kernel Data Forms Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueColumnExistsChainChartsKernelDataFormsStatement.lean

import Mathlib
import Definitions.hex_9a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnExistsChainChartsKernelDataForms
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingYAlt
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


