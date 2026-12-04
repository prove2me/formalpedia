-- Prove2me | Definitions.hex_0e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinsumRestrictedFamilyEqProdFinsum
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinsumRestrictedFamilyEqProdFinsum
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T20:49:58.546348+00:00
-- url     : https://prove2.me/theorems/0eeb7ca2-8a63-522b-ad43-39b6bb4c479a
-- title:
--   Finsum Restricted Family Eq Prod Finsum
-- statement:
--   Definitions and structural lemmas for Finsum Restricted Family Eq Prod Finsum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FinsumRestrictedFamilyEqProdFinsum.lean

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


