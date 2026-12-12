-- Prove2me | Definitions.hex_cf.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleSectionsVanishingOriginSeparatingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleSectionsVanishingOriginSeparatingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:16:18.665612+00:00
-- url     : https://prove2.me/theorems/cfcd43b9-95c0-59e7-9942-1ea07fde5575
-- title:
--   Exists Ample Sections Vanishing Origin Separating Statement
-- statement:
--   Definitions and structural lemmas for Exists Ample Sections Vanishing Origin Separating Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAmpleSectionsVanishingOriginSeparatingStatement.lean

import Mathlib
import Definitions.hex_24.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleSectionsVanishingOriginSeparating
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory


