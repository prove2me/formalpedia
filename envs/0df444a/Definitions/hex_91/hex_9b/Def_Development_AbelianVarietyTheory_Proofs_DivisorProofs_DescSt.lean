-- Prove2me | Definitions.hex_91.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescSt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescSt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T02:02:51.251492+00:00
-- url     : https://prove2.me/theorems/919b3c8a-6519-5fa2-91c5-51a60b6947ae
-- title:
--   Desc St
-- statement:
--   Definitions and structural lemmas for Desc St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescSt.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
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


