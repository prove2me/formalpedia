-- Prove2me | Definitions.hex_2e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalVectorFieldUniqueCombinationBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalVectorFieldUniqueCombinationBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:17:14.152589+00:00
-- url     : https://prove2.me/theorems/2eeea075-d9be-5209-88ed-b4bce9e089b9
-- title:
--   Vertical Vector Field Unique Combination Basis
-- statement:
--   Definitions and structural lemmas for Vertical Vector Field Unique Combination Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalVectorFieldUniqueCombinationBasis.lean

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_0e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualNumberPointOfVectorFieldStatement
import Definitions.hex_09.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffsTangentVectorTranslatedBasisStatement
import Definitions.hex_74.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTranslateCoefficientsZeroStatement
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono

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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.VertSpan
open GlobalTheory.Points (le_preimage_mono)
end GlobalTheory.VertSpan


