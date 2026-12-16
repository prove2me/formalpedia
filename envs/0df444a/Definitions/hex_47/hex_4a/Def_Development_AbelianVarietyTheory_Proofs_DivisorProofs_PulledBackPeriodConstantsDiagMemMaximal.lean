-- Prove2me | Definitions.hex_47.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackPeriodConstantsDiagMemMaximal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackPeriodConstantsDiagMemMaximal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:47:28.661637+00:00
-- url     : https://prove2.me/theorems/474a3bd8-1c72-56d7-a5dd-0d4ff5e6e842
-- title:
--   Pulled Back Period Constants Diag Mem Maximal
-- statement:
--   Definitions and structural lemmas for Pulled Back Period Constants Diag Mem Maximal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PulledBackPeriodConstantsDiagMemMaximal.lean

import Mathlib
import Definitions.hex_69.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRel
import Definitions.hex_c4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataPeriodDiagonalMemMaxIdealMulGeneStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.PeriodPos
end GlobalTheory.PeriodPos


