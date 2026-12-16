-- Prove2me | Definitions.hex_74.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueRelationSectionsThroughGeneratingIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueRelationSectionsThroughGeneratingIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:36:10.277173+00:00
-- url     : https://prove2.me/theorems/742d7d8f-59bf-559a-b366-010c025057e2
-- title:
--   Point Value Relation Sections Through Generating Iso Statement
-- statement:
--   Definitions and structural lemmas for Point Value Relation Sections Through Generating Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointValueRelationSectionsThroughGeneratingIsoStatement.lean

import Mathlib
import Definitions.hex_1a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueRelationSectionsThroughGeneratingIso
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


