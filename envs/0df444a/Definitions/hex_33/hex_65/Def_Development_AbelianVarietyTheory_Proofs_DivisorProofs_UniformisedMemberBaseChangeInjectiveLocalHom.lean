-- Prove2me | Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedMemberBaseChangeInjectiveLocalHom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedMemberBaseChangeInjectiveLocalHom
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:43:12.0564+00:00
-- url     : https://prove2.me/theorems/3365ae39-be20-5741-a3bb-3b7a35ad3388
-- title:
--   Uniformised Member Base Change Injective Local Hom
-- statement:
--   Definitions and structural lemmas for Uniformised Member Base Change Injective Local Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedMemberBaseChangeInjectiveLocalHom.lean

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemberBaseChangeInjectiveLocalCompleteNormal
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
noncomputable section
namespace GlobalTheory.GSep.MemBC
open GlobalTheory.ArcPull GlobalTheory.Poinc.Sep.MemBC
end GlobalTheory.GSep.MemBC


