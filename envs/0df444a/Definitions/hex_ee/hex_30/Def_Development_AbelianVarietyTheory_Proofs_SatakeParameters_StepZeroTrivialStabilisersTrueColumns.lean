-- Prove2me | Definitions.hex_ee.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroTrivialStabilisersTrueColumns
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroTrivialStabilisersTrueColumns
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T14:07:19.870466+00:00
-- url     : https://prove2.me/theorems/ee308144-d5c8-5923-9d2a-025917c96968
-- title:
--   Step Zero Trivial Stabilisers True Columns
-- statement:
--   Definitions and structural lemmas for Step Zero Trivial Stabilisers True Columns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepZeroTrivialStabilisersTrueColumns.lean

import Mathlib
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Pdv.StabZero
open GlobalTheory.Mem.Col2.ClsZero
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
end GlobalTheory.Pdv.StabZero
namespace GlobalTheory.Pdv
open GlobalTheory.Pdv.StabZero
end GlobalTheory.Pdv
end


