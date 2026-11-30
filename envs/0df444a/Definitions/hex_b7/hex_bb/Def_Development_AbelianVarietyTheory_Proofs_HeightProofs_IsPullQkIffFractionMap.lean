-- Prove2me | Definitions.hex_b7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMap
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:02:11.205743+00:00
-- url     : https://prove2.me/theorems/b7bb93f5-84ea-58fb-86b0-705f61e60af7
-- title:
--   Is Pull Qk Iff Fraction Map
-- statement:
--   Definitions and structural lemmas for Is Pull Qk Iff Fraction Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsPullQkIffFractionMap.lean

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QkPullDirect
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.TorusExt GlobalTheory.ArcPull GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints
open scoped CategoryTheory.Obj
section Charts
variable {X X' Y Y' Y'' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
end Charts
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'}
end GlobalTheory.QkPullDirect


