-- Prove2me | Definitions.hex_44.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescendedHeatConnectionOnAbelianFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescendedHeatConnectionOnAbelianFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:59:40.698154+00:00
-- url     : https://prove2.me/theorems/449fd9d7-4231-5dea-a9d6-079ef43cf7f0
-- title:
--   Exists Descended Heat Connection On Abelian Fibre Statement
-- statement:
--   Definitions and structural lemmas for Exists Descended Heat Connection On Abelian Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescendedHeatConnectionOnAbelianFibreStatement.lean

import Mathlib
import Definitions.hex_e6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescendedHeatConnectionOnAbelianFibre
import Definitions.hex_10.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkDerField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HeatConn


