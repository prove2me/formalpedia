-- Prove2me | Definitions.hex_43.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataFromLowerBaseAfterMonomialExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataFromLowerBaseAfterMonomialExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:03:59.469605+00:00
-- url     : https://prove2.me/theorems/43905f36-dd52-5700-8ae8-adb6ae1462f3
-- title:
--   Deg Data From Lower Base After Monomial Extension
-- statement:
--   Definitions and structural lemmas for Deg Data From Lower Base After Monomial Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegDataFromLowerBaseAfterMonomialExtension.lean

import Mathlib
import Definitions.hex_69.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRel
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinesPolarisedDataBaseChangeSymmetric
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoCompGroupPullbackIsoStatement
import Definitions.hex_06.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRelationPullbackMonomialConstantsStatement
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
namespace GlobalTheory.PullFrom
end GlobalTheory.PullFrom


