-- Prove2me | Definitions.hex_ca.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSemiAbelianModelAfterExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSemiAbelianModelAfterExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:46:03.923013+00:00
-- url     : https://prove2.me/theorems/cabd0ba1-ec2f-568d-aa41-a890bb57b2cc
-- title:
--   Exists Split Semi Abelian Model After Extension
-- statement:
--   Definitions and structural lemmas for Exists Split Semi Abelian Model After Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitSemiAbelianModelAfterExtension.lean

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_a8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianModelFiniteExtCompleteDVR
import Definitions.hex_fd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrSplitExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Ex.OneGen
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SplitSemiAbModel
end GlobalTheory.SplitSemiAbModel


