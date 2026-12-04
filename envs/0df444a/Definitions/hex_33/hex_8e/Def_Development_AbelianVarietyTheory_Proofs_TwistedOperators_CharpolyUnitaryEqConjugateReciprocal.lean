-- Prove2me | Definitions.hex_33.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharpolyUnitaryEqConjugateReciprocal
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharpolyUnitaryEqConjugateReciprocal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:35:55.645843+00:00
-- url     : https://prove2.me/theorems/338e0970-5878-553e-995a-46471eb20f2a
-- title:
--   Charpoly Unitary Eq Conjugate Reciprocal
-- statement:
--   Definitions and structural lemmas for Charpoly Unitary Eq Conjugate Reciprocal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CharpolyUnitaryEqConjugateReciprocal.lean

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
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
namespace GlobalTheory.TrEll
end GlobalTheory.TrEll


