-- Prove2me | Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartRootsHoldsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartRootsHoldsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T13:59:37.169414+00:00
-- url     : https://prove2.me/theorems/e6fff2da-55f1-5848-ac9e-79beb56c934b
-- title:
--   Chart Roots Holds Statement
-- statement:
--   Definitions and structural lemmas for Chart Roots Holds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartRootsHoldsStatement.lean

import Mathlib
import Definitions.hex_3d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartRootsHolds
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht


