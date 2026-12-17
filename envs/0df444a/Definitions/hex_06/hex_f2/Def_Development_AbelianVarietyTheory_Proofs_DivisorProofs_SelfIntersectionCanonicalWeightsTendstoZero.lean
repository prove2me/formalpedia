-- Prove2me | Definitions.hex_06.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionCanonicalWeightsTendstoZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionCanonicalWeightsTendstoZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T16:05:26.216256+00:00
-- url     : https://prove2.me/theorems/06f29e53-1714-5376-b7be-73fabc707fcc
-- title:
--   Self Intersection Canonical Weights Tendsto Zero
-- statement:
--   Definitions and structural lemmas for Self Intersection Canonical Weights Tendsto Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionCanonicalWeightsTendstoZero.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_56.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricDegreeProjectionFormulaSelfInterPowStatement
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFunctionFieldQuotientSubfieldEqDegreeStatement
import Definitions.hex_9b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjectiveSpaceMorphismOfGeneratingSectionStatement
import Definitions.hex_39.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormBasepointFreeSectionsLeOneFubiniStudyStatement
import Definitions.hex_e7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveSpaceOrderArithVarietyFubiniStudyDegreStatement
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


