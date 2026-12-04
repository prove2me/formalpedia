-- Prove2me | Definitions.hex_98.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHvPrimaryKernelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHvPrimaryKernelStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T06:57:35.875159+00:00
-- url     : https://prove2.me/theorems/98e94a84-93fb-5ed4-9f84-6f172d50c97a
-- title:
--   Sum Hv Primary Kernel Statement
-- statement:
--   Definitions and structural lemmas for Sum Hv Primary Kernel Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SumHvPrimaryKernelStatement.lean

import Mathlib
import Definitions.hex_48.hex_40.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHvPrimaryKernel
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt


