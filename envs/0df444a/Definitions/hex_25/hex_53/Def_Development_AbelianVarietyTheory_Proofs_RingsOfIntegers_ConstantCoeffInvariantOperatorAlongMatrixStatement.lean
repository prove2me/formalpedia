-- Prove2me | Definitions.hex_25.hex_53.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffInvariantOperatorAlongMatrixStatement
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffInvariantOperatorAlongMatrixStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T05:09:37.695568+00:00
-- url     : https://prove2.me/theorems/2553e38e-1966-5fed-a443-3c85cd9949b0
-- title:
--   Constant Coeff Invariant Operator Along Matrix Statement
-- statement:
--   Definitions and structural lemmas for Constant Coeff Invariant Operator Along Matrix Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantCoeffInvariantOperatorAlongMatrixStatement.lean

import Mathlib
import Definitions.hex_56.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffInvariantOperatorAlongMatrix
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


