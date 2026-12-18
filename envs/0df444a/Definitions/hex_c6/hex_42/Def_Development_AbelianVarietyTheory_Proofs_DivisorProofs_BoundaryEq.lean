-- Prove2me | Definitions.hex_c6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:09:27.193502+00:00
-- url     : https://prove2.me/theorems/c642afc9-a786-55dd-8b78-2714c453a9df
-- title:
--   Boundary Eq
-- statement:
--   Definitions and structural lemmas for Boundary Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryEq.lean

import Mathlib
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_e0.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRadicalSpanProdRelativeRegularParametersStatement
import Definitions.hex_45.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealAlongLocalSpecVanishingIdealComplEqSpanStatement
import Definitions.hex_48.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAbelianLocusOfMemRangeSiegelModuliChartStatement
import Definitions.hex_d7.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianLocusPointMemRangeSiegelModuliOpenImmersiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc
open ReciprocityTheory.AnForm.R
open scoped CategoryTheory.Obj
namespace GlobalTheory.BdEqChart
end GlobalTheory.BdEqChart


