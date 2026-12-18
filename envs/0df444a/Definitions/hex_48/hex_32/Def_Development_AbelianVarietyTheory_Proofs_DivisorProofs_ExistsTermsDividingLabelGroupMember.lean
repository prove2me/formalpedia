-- Prove2me | Definitions.hex_48.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTermsDividingLabelGroupMember
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTermsDividingLabelGroupMember
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:53:02.166482+00:00
-- url     : https://prove2.me/theorems/4832fc75-1182-5911-838c-ef500757fad4
-- title:
--   Exists Terms Dividing Label Group Member
-- statement:
--   Definitions and structural lemmas for Exists Terms Dividing Label Group Member, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTermsDividingLabelGroupMember.lean

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_3a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemberTermsIntegralUnitShiftStatement
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
noncomputable section
namespace GlobalTheory.Poinc.Sep
end GlobalTheory.Poinc.Sep


