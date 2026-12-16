-- Prove2me | Definitions.hex_13.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemberTermsIsThetaTermsTorsionFramesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemberTermsIsThetaTermsTorsionFramesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:47:52.452073+00:00
-- url     : https://prove2.me/theorems/1390fa18-5693-519d-a316-de857fe6b04d
-- title:
--   Member Terms Is Theta Terms Torsion Frames Statement
-- statement:
--   Definitions and structural lemmas for Member Terms Is Theta Terms Torsion Frames Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemberTermsIsThetaTermsTorsionFramesStatement.lean

import Mathlib
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemberTermsIsThetaTermsTorsionFrames
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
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


