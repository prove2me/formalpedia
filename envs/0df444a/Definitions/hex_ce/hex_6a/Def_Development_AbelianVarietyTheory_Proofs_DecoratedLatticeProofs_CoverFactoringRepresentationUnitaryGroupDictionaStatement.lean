-- Prove2me | Definitions.hex_ce.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoverFactoringRepresentationUnitaryGroupDictionaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoverFactoringRepresentationUnitaryGroupDictionaStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:02:07.362714+00:00
-- url     : https://prove2.me/theorems/ce6abc48-12ab-56d7-9f91-15d51fe53899
-- title:
--   Cover Factoring Representation Unitary Group Dictiona Statement
-- statement:
--   Definitions and structural lemmas for Cover Factoring Representation Unitary Group Dictiona Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CoverFactoringRepresentationUnitaryGroupDictionaStatement.lean

import Mathlib
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoverFactoringRepresentationUnitaryGroupDictiona
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_17.hex_d7.Def_Formalism_FormalDegreeBessel_StatementIO
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta Matrix GlobalTheory.RealPar
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsWtOn IsKTypeOf IsDS IsSqIntOn UJset)
open scoped InnerProductSpace


