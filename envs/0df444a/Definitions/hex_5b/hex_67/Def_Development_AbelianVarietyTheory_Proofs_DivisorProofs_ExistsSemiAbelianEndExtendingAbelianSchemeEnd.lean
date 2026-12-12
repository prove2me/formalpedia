-- Prove2me | Definitions.hex_5b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianEndExtendingAbelianSchemeEnd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianEndExtendingAbelianSchemeEnd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:22:05.143502+00:00
-- url     : https://prove2.me/theorems/5b6747f3-a446-5611-8a01-222df83113e9
-- title:
--   Exists Semi Abelian End Extending Abelian Scheme End
-- statement:
--   Definitions and structural lemmas for Exists Semi Abelian End Extending Abelian Scheme End, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemiAbelianEndExtendingAbelianSchemeEnd.lean

import Mathlib
import Definitions.hex_ac.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndOnId
import Definitions.hex_06.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatEnd
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_ac.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericIsomorphismProductModels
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
open GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Sep.Spz Classical
open Formalism.L2.Pj
noncomputable section
namespace GlobalTheory.Poinc.Sep.Spz
end GlobalTheory.Poinc.Sep.Spz


