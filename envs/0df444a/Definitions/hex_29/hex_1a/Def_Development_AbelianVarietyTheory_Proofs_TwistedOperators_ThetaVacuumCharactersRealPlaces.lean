-- Prove2me | Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaVacuumCharactersRealPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaVacuumCharactersRealPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:02.710489+00:00
-- url     : https://prove2.me/theorems/291a0358-08d3-5132-a182-a55d971cc654
-- title:
--   Theta Vacuum Characters Real Places
-- statement:
--   Definitions and structural lemmas for Theta Vacuum Characters Real Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaVacuumCharactersRealPlaces.lean

import Mathlib
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_34.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_VacuumFockVectors
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_5a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignaturesStatement
import Definitions.hex_1f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTraceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
namespace GlobalTheory.VacuumCharacter
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.VacuumCharacter
end


