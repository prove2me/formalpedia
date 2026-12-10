-- Prove2me | Definitions.hex_e6.hex_bc.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsUnitaryAutomorphicFormOfWeightVectorValued
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsUnitaryAutomorphicFormOfWeightVectorValued
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T14:14:47.023871+00:00
-- url     : https://prove2.me/theorems/e6bced2a-ffda-5d60-b280-6255ec088782
-- title:
--   Exists Unitary Automorphic Form Of Weight Vector Valued
-- statement:
--   Definitions and structural lemmas for Exists Unitary Automorphic Form Of Weight Vector Valued, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsUnitaryAutomorphicFormOfWeightVectorValued.lean

import Mathlib
import Definitions.hex_e1.hex_ad.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsAdmissibleEquivariantFormsRep
import Definitions.hex_5b.hex_f2.Def_Development_AutomorphicArithmetic_DivisorFrames_SpanHighestWeightRepUnitaryGroupRealPointsImageE
import Definitions.hex_4b.hex_0a.Def_Development_AutomorphicArithmetic_DivisorFrames_HasWeightAtOfNeZeroIntertwining
import Definitions.hex_74.hex_43.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsInvariantNondegeneratePairingWeightRepNabl
import Definitions.hex_37.hex_e7.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteDimensionalNablaTAndContinuousWtOp
import Definitions.hex_8b.hex_0b.Def_Development_AutomorphicArithmetic_DivisorFrames_IsAutFormUOfVectorValuedInvariant
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.FrameAut Formalism.CohomologicalDescent.DepthNonnegative


