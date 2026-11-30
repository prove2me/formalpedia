-- Prove2me | Definitions.hex_ee.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtendLineBundleFactorial
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtendLineBundleFactorial
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:28:13.785056+00:00
-- url     : https://prove2.me/theorems/eea10924-ce11-589c-bcb9-300189f6e5ea
-- title:
--   Extend Line Bundle Factorial
-- statement:
--   Definitions and structural lemmas for Extend Line Bundle Factorial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExtendLineBundleFactorial.lean

import Mathlib
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_0f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlueLineBundlesStatement
import Definitions.hex_d1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LbIsoOfDisjointCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace GlobalTheory.ExtendLineBundleComponents
end GlobalTheory.ExtendLineBundleComponents


