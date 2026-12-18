-- Prove2me | Definitions.hex_33.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHeatOperatorsAbelianLocusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHeatOperatorsAbelianLocusStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T06:25:10.45274+00:00
-- url     : https://prove2.me/theorems/338951ae-25b0-5e82-b99f-82a92cf1f0cf
-- title:
--   Exists Local Heat Operators Abelian Locus Statement
-- statement:
--   Definitions and structural lemmas for Exists Local Heat Operators Abelian Locus Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalHeatOperatorsAbelianLocusStatement.lean

import Mathlib
import Definitions.hex_db.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHeatOperatorsAbelianLocus
import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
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


