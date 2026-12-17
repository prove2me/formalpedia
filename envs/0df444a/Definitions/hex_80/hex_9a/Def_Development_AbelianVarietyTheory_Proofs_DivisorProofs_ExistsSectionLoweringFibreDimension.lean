-- Prove2me | Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionLoweringFibreDimension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionLoweringFibreDimension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:03:14.696008+00:00
-- url     : https://prove2.me/theorems/809a8051-0a3c-55a3-b8f9-98e0e185189c
-- title:
--   Exists Section Lowering Fibre Dimension
-- statement:
--   Definitions and structural lemmas for Exists Section Lowering Fibre Dimension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionLoweringFibreDimension.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_c7.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGenericFibreClosureInterResidueCharFibreStatement
import Definitions.hex_cf.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimDropAndFiniteOfDimZeroStatement
import Definitions.hex_a6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjArithResidueCharFibreStructureStatement
import Definitions.hex_2f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionsCutGenericFibreFiniteStatement
import Definitions.hex_d9.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonZeroAmpleSectionsVerticalStatement
import Definitions.hex_9f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularNonvanishingLocusSectionPropertiesStatement
import Definitions.hex_b5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmplePowSectionNonvanishingOnClosedStatement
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
set_option autoImplicit false
namespace GlobalTheory.HSAmp
end GlobalTheory.HSAmp


