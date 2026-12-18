-- Prove2me | Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackPointDescendsAlgClosedSubfieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackPointDescendsAlgClosedSubfieldStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:22:30.667327+00:00
-- url     : https://prove2.me/theorems/19f3cdae-7960-5994-96c1-a289bed6f369
-- title:
--   Grp Pullback Point Descends Alg Closed Subfield Statement
-- statement:
--   Definitions and structural lemmas for Grp Pullback Point Descends Alg Closed Subfield Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpPullbackPointDescendsAlgClosedSubfieldStatement.lean

import Mathlib
import Definitions.hex_00.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackPointDescendsAlgClosedSubfield
import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_15.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtalePointOfExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


