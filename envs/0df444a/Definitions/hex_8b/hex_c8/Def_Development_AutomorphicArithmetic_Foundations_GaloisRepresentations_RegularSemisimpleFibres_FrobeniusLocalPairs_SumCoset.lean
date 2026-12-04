-- Prove2me | Definitions.hex_8b.hex_c8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_SumCoset
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_SumCoset
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:50:45.290844+00:00
-- url     : https://prove2.me/theorems/8bc88243-2ae9-5796-a44d-9bace454a8ab
-- title:
--   Sum Coset
-- statement:
--   Definitions and structural lemmas for Sum Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/SumCoset.lean

import Mathlib
import Definitions.hex_3a.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_LiftFactorization
import Definitions.hex_fe.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubiniHolds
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
open PositivityTheory.Rg.Tf.Loc UpperTheory.V.Z.Tf.Orb


