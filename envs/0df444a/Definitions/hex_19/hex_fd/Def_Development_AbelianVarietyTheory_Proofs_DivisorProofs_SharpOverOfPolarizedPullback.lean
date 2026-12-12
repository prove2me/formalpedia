-- Prove2me | Definitions.hex_19.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpOverOfPolarizedPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpOverOfPolarizedPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:53:46.693061+00:00
-- url     : https://prove2.me/theorems/19fd2144-6559-57ba-97ad-bf6b13f8b0cc
-- title:
--   Sharp Over Of Polarized Pullback
-- statement:
--   Definitions and structural lemmas for Sharp Over Of Polarized Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SharpOverOfPolarizedPullback.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
import Definitions.hex_e5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerPresentationEndomorphismsPullback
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
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc


