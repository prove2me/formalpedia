-- Prove2me | Definitions.hex_06.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRelationPullbackMonomialConstantsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRelationPullbackMonomialConstantsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:33:36.700891+00:00
-- url     : https://prove2.me/theorems/06689358-ef6d-5b08-8b7f-7703f0966469
-- title:
--   Period Relation Pullback Monomial Constants Statement
-- statement:
--   Definitions and structural lemmas for Period Relation Pullback Monomial Constants Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodRelationPullbackMonomialConstantsStatement.lean

import Mathlib
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRelationPullbackMonomialConstants
import Mathlib
import Definitions.hex_69.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRel
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinesPolarisedDataBaseChangeSymmetric
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart GlobalTheory.PrimCocycle
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


