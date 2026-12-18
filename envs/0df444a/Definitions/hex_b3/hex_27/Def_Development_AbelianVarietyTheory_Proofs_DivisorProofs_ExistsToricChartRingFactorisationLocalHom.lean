-- Prove2me | Definitions.hex_b3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToricChartRingFactorisationLocalHom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToricChartRingFactorisationLocalHom
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:42:09.626717+00:00
-- url     : https://prove2.me/theorems/b327cf94-44f8-56fd-bb8b-78c430cc1aa0
-- title:
--   Exists Toric Chart Ring Factorisation Local Hom
-- statement:
--   Definitions and structural lemmas for Exists Toric Chart Ring Factorisation Local Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsToricChartRingFactorisationLocalHom.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_8d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplAtFactorOfIsAdicComplete
import Definitions.hex_d8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingAndIsDomainOfIsComplAt
import Definitions.hex_6c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentIndepOfIsComplAt
import Definitions.hex_48.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingEquivPowerSeriesPrescribedParametersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TChart
end GlobalTheory.TChart


