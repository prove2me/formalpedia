-- Prove2me | Definitions.hex_27.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DeRhamRestrictionTraceDegreeOne
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DeRhamRestrictionTraceDegreeOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:59:36.649846+00:00
-- url     : https://prove2.me/theorems/273c5c3e-57a0-55aa-8f61-10b9bc8f92da
-- title:
--   De Rham Restriction Trace Degree One
-- statement:
--   Definitions and structural lemmas for De Rham Restriction Trace Degree One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/DeRhamRestrictionTraceDegreeOne.lean

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_52.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceCechCochainFractionEqSumFibreStatement
import Definitions.hex_9d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTopDegreeCoefficientFormAndEqOnTopFormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct


