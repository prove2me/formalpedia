-- Prove2me | Definitions.hex_d5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberUnitTranslateEqIdFieldPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberUnitTranslateEqIdFieldPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:57:49.766423+00:00
-- url     : https://prove2.me/theorems/d52a32fa-94b3-5ffe-89e8-1030076a6a9c
-- title:
--   Dual Number Unit Translate Eq Id Field Points
-- statement:
--   Definitions and structural lemmas for Dual Number Unit Translate Eq Id Field Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberUnitTranslateEqIdFieldPoints.lean

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTranslateCoefficientsZero
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompProdOfFn
import Definitions.hex_b5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfClosedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LogKS Formalism.L2.Pj
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.InfTranslPts
end GlobalTheory.InfTranslPts


