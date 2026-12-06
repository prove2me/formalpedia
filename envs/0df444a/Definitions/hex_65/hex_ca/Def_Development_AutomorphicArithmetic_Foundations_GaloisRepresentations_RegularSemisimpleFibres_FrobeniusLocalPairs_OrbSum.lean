-- Prove2me | Definitions.hex_65.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_OrbSum
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_OrbSum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:50:07.801052+00:00
-- url     : https://prove2.me/theorems/65caac09-49a7-5bb9-8fcb-3725bb798c24
-- title:
--   Orb Sum
-- statement:
--   Definitions and structural lemmas for Orb Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/OrbSum.lean

import Mathlib
import Definitions.hex_3a.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_LiftFactorization
import Definitions.hex_d1.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_AvgInt
import Definitions.hex_fb.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_OneCoset
import Definitions.hex_ff.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_VolIdx
import Definitions.hex_8b.hex_c8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_SumCoset
import Definitions.hex_12.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFiniteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open scoped Classical ENNReal
namespace UpperTheory.Gal.InertialTypesAlt.L
open PositivityTheory.Rg.Tf.Loc UpperTheory.V.Z.Tf.Orb
end UpperTheory.Gal.InertialTypesAlt.L


