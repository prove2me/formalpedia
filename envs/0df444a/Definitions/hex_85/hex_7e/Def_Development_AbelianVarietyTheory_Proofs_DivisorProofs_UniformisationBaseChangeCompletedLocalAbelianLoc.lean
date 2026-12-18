-- Prove2me | Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBaseChangeCompletedLocalAbelianLoc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBaseChangeCompletedLocalAbelianLoc
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:09:11.570903+00:00
-- url     : https://prove2.me/theorems/857e4e99-aea1-593c-bf74-01a08f218bba
-- title:
--   Uniformisation Base Change Completed Local Abelian Loc
-- statement:
--   Definitions and structural lemmas for Uniformisation Base Change Completed Local Abelian Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationBaseChangeCompletedLocalAbelianLoc.lean

import Mathlib
import Definitions.hex_34.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMapOfIsPullDeg
import Definitions.hex_48.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBaseChangeOfKernelInGeneratingOpen
import Definitions.hex_78.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoTransOfSelfPt
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_08.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SharpOverIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
namespace GlobalTheory.Poinc.Eq8.PullComplete
end GlobalTheory.Poinc.Eq8.PullComplete


