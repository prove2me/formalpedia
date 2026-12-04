-- Prove2me | Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorEquivalence
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorEquivalence
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:37:51.580903+00:00
-- url     : https://prove2.me/theorems/05bd33ad-d8c6-5289-9bad-92b044001cf0
-- title:
--   Unitary Factor Equivalence
-- statement:
--   Definitions and structural lemmas for Unitary Factor Equivalence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFactorEquivalence.lean

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectorsStatement
import Definitions.hex_b5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothIntertwinerExtensionStatement
import Definitions.hex_28.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IrreducibleKStableFiniteSubspaceStatement
import Definitions.hex_25.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNonzeroKFiniteStatement
import Definitions.hex_6b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerNonzeroOnGeneratingSetStatement
import Definitions.hex_af.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoundedIntertwinerSchurStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.UnitaryFromModules
end GlobalTheory.UnitaryFromModules
end


