-- Prove2me | Definitions.hex_10.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffsTangentVectorTranslatedBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffsTangentVectorTranslatedBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:00:40.664488+00:00
-- url     : https://prove2.me/theorems/10b9485b-48f8-5e25-969f-e2f7beeac11f
-- title:
--   Exists Coeffs Tangent Vector Translated Basis
-- statement:
--   Definitions and structural lemmas for Exists Coeffs Tangent Vector Translated Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoeffsTangentVectorTranslatedBasis.lean

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompProdOfFn
import Definitions.hex_48.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTanBasisOfUniqueCombination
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
noncomputable section
namespace GlobalTheory.VertSpan
end GlobalTheory.VertSpan


