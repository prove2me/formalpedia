-- Prove2me | Definitions.hex_a0.hex_32.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCmEmbeddingEigenvectorSum
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCmEmbeddingEigenvectorSum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:17:16.49588+00:00
-- url     : https://prove2.me/theorems/a032f142-58fc-5e36-bb46-96d12d2e422a
-- title:
--   Exists Unique Cm Embedding Eigenvector Sum
-- statement:
--   Definitions and structural lemmas for Exists Unique Cm Embedding Eigenvector Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsUniqueCmEmbeddingEigenvectorSum.lean

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
namespace GlobalTheory.Frames
end GlobalTheory.Frames


