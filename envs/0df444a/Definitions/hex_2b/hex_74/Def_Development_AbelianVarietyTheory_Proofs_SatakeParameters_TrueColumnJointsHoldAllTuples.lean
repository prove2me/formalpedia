-- Prove2me | Definitions.hex_2b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnJointsHoldAllTuples
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnJointsHoldAllTuples
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:34:08.458852+00:00
-- url     : https://prove2.me/theorems/2b74fc8d-ce67-54eb-8db6-5196707a7b41
-- title:
--   True Column Joints Hold All Tuples
-- statement:
--   Definitions and structural lemmas for True Column Joints Hold All Tuples, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueColumnJointsHoldAllTuples.lean

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_6c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroFormIdentificationRefTupleEqIdStatement
import Definitions.hex_ba.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointsAtSplitUnramifiedPlacesOfChainChartsStatement
import Definitions.hex_8e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnExistsChainChartsKernelDataFormsStatement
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
namespace GlobalTheory.TwU.AllTuples
end GlobalTheory.TwU.AllTuples


