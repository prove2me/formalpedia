-- Prove2me | Definitions.hex_3c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPointRescaleSameTorsionPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPointRescaleSameTorsionPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:35:10.08123+00:00
-- url     : https://prove2.me/theorems/3cddd333-ddde-5836-a859-ba4295ce84f1
-- title:
--   Exists Level Point Rescale Same Torsion Point
-- statement:
--   Definitions and structural lemmas for Exists Level Point Rescale Same Torsion Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelPointRescaleSameTorsionPoint.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_b2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFamCoefVal
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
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
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.QLevelRescale
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
end GlobalTheory.QLevelRescale


