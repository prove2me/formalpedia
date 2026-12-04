-- Prove2me | Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalDegreeRealPlaceUpperBoundOfHarishChandra
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalDegreeRealPlaceUpperBoundOfHarishChandra
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:01:38.241908+00:00
-- url     : https://prove2.me/theorems/526fdb5f-2303-5205-a892-71d7ca04eeef
-- title:
--   Formal Degree Real Place Upper Bound Of Harish Chandra
-- statement:
--   Definitions and structural lemmas for Formal Degree Real Place Upper Bound Of Harish Chandra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalDegreeRealPlaceUpperBoundOfHarishChandra.lean

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardMeasureUnitaryPQEqVolumeSmulCompactDualStatement
import Definitions.hex_43.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvIntegralSqDiscreteSeriesCoefficientCompactDuaStatement
import Definitions.hex_8f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftModelParameterDecreasingHalfIntegralWidthStatement
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalDegreeDivVolumeUnitaryGroupLogBoundStatement
import Definitions.hex_c0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftRowsAntitoneSignatureRankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
namespace GlobalTheory.LowRow
end GlobalTheory.LowRow


