-- Prove2me | Definitions.hex_23.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFunctionFieldQuotientSubfieldEqDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFunctionFieldQuotientSubfieldEqDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:24:45.945611+00:00
-- url     : https://prove2.me/theorems/233e6722-de79-5ed7-b9e8-126f5f42ad3c
-- title:
--   Finrank Function Field Quotient Subfield Eq Degree
-- statement:
--   Definitions and structural lemmas for Finrank Function Field Quotient Subfield Eq Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFunctionFieldQuotientSubfieldEqDegree.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_0d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormPowerIntegralHermLineBundlePowStatement
import Definitions.hex_c4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundleGeometricDegreeRaiseWeightStatement
import Definitions.hex_56.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricDegreeProjectionFormulaSelfInterPowStatement
import Definitions.hex_1a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFubiniStudyWeightsBoundedDifferenceStatement
import Definitions.hex_9b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjectiveSpaceMorphismOfGeneratingSectionStatement
import Definitions.hex_e7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveSpaceOrderArithVarietyFubiniStudyDegreStatement
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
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
namespace GlobalTheory.HSAmp
end GlobalTheory.HSAmp


