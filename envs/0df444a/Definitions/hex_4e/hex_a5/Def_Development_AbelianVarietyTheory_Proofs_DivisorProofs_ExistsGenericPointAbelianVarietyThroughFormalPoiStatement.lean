-- Prove2me | Definitions.hex_4e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointAbelianVarietyThroughFormalPoiStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointAbelianVarietyThroughFormalPoiStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:20:21.549668+00:00
-- url     : https://prove2.me/theorems/4ea581c6-2cf1-5ad0-82e3-32bda2e2a7c6
-- title:
--   Exists Generic Point Abelian Variety Through Formal Poi Statement
-- statement:
--   Definitions and structural lemmas for Exists Generic Point Abelian Variety Through Formal Poi Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericPointAbelianVarietyThroughFormalPoiStatement.lean

import Mathlib
import Definitions.hex_2d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointAbelianVarietyThroughFormalPoi
import Mathlib
import Definitions.hex_15.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOpSub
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


