-- Prove2me | Definitions.hex_ed.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartDepthLeOfCharacterFlags
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartDepthLeOfCharacterFlags
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:25.208426+00:00
-- url     : https://prove2.me/theorems/ed2dee36-3fb8-5a75-96bc-2f0fe142f10f
-- title:
--   Chart Depth Le Of Character Flags
-- statement:
--   Definitions and structural lemmas for Chart Depth Le Of Character Flags, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ChartDepthLeOfCharacterFlags.lean

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_d4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharacterGermValuationEqColumnTypedStatement
import Definitions.hex_18.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartLocalDepthLeOfValuedExtensionBoundStatement
import Definitions.hex_dd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeDirectionsEigenbasisValuedIntegersStatement
import Definitions.hex_2e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalBiextensionIntegralChartValuedExtensStatement
import Definitions.hex_e2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValuationBlockPolynomialGeProdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CharDepth
end GlobalTheory.CharDepth


