-- Prove2me | Definitions.hex_1f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionsHaveSameZeroSchemeOfLineBundleIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionsHaveSameZeroSchemeOfLineBundleIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:36:14.496485+00:00
-- url     : https://prove2.me/theorems/1f4e0aa9-a967-5c1d-bbf7-03a7a6146dd4
-- title:
--   Exists Sections Have Same Zero Scheme Of Line Bundle Iso
-- statement:
--   Definitions and structural lemmas for Exists Sections Have Same Zero Scheme Of Line Bundle Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionsHaveSameZeroSchemeOfLineBundleIso.lean

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f6.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.LogPair
open scoped TensorProduct
namespace GlobalTheory.LogPair
end GlobalTheory.LogPair


