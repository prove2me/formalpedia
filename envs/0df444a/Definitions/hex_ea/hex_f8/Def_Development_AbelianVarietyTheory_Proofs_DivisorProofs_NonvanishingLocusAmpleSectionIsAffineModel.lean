-- Prove2me | Definitions.hex_ea.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingLocusAmpleSectionIsAffineModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingLocusAmpleSectionIsAffineModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:32:20.453813+00:00
-- url     : https://prove2.me/theorems/eaf88201-6cbe-59df-82cd-3a2f20d3b77d
-- title:
--   Nonvanishing Locus Ample Section Is Affine Model
-- statement:
--   Definitions and structural lemmas for Nonvanishing Locus Ample Section Is Affine Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonvanishingLocusAmpleSectionIsAffineModel.lean

import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundlePowSectionsRationalFunctionsLociStatement
import Definitions.hex_9f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularNonvanishingLocusSectionPropertiesStatement
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_fe.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProperSemiAbelianFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AffModel
end GlobalTheory.AffModel


