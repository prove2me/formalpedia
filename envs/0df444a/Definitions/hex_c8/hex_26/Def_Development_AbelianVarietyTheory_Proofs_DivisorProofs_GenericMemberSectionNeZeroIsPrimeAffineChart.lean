-- Prove2me | Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericMemberSectionNeZeroIsPrimeAffineChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericMemberSectionNeZeroIsPrimeAffineChart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T18:47:07.849479+00:00
-- url     : https://prove2.me/theorems/c8264eda-d607-5dbd-b84d-58c6b154a8eb
-- title:
--   Generic Member Section Ne Zero Is Prime Affine Chart
-- statement:
--   Definitions and structural lemmas for Generic Member Section Ne Zero Is Prime Affine Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericMemberSectionNeZeroIsPrimeAffineChart.lean

import Mathlib
import Definitions.hex_72.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenVar
import Definitions.hex_92.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericLinearFormPrime
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.GenericMember
open GlobalTheory.ThickeningDetermines (secIdeal)
open scoped TensorProduct
namespace GlobalTheory.GenericMember
end GlobalTheory.GenericMember


