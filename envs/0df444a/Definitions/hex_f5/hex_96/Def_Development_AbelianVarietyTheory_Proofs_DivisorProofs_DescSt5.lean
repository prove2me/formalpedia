-- Prove2me | Definitions.hex_f5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescSt5
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescSt5
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T02:31:27.880488+00:00
-- url     : https://prove2.me/theorems/f596abc6-5254-5fb4-bf56-3adb635dba1d
-- title:
--   Desc St5
-- statement:
--   Definitions and structural lemmas for Desc St5, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescSt5.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_91.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescSt
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_93.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDescentFromCompleteRegularChartsStatement
import Definitions.hex_a1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedGroupAbelianLocusAndRelDimStatement
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSharpGen
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc GlobalTheory.SiegJoin
namespace GlobalTheory.SiegDescent
end GlobalTheory.SiegDescent


