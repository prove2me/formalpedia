-- Prove2me | Definitions.hex_19.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLineBundlePullbackBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLineBundlePullbackBaseChange
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T06:09:06.308761+00:00
-- url     : https://prove2.me/theorems/19ad4437-0235-5380-a756-aeebf8f3f659
-- title:
--   Symmetric Line Bundle Pullback Base Change
-- statement:
--   Definitions and structural lemmas for Symmetric Line Bundle Pullback Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLineBundlePullbackBaseChange.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
namespace GlobalTheory.SymBaseChange
end GlobalTheory.SymBaseChange


