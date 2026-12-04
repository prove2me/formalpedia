-- Prove2me | Definitions.hex_1c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceFormGramPowerBasisHermitianNondegenerate
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceFormGramPowerBasisHermitianNondegenerate
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:15:55.559314+00:00
-- url     : https://prove2.me/theorems/1cdc475d-be21-57bf-8d1a-8b9009cc369d
-- title:
--   Trace Form Gram Power Basis Hermitian Nondegenerate
-- statement:
--   Definitions and structural lemmas for Trace Form Gram Power Basis Hermitian Nondegenerate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TraceFormGramPowerBasisHermitianNondegenerate.lean

import Mathlib
import Definitions.hex_93.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoordEquivApply
import Definitions.hex_bf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StarStarOfInvol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
namespace GlobalTheory.TrUnitLat
end GlobalTheory.TrUnitLat


