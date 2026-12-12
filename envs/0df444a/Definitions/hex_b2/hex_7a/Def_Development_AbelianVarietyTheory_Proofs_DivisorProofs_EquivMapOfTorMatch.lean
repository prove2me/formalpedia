-- Prove2me | Definitions.hex_b2.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivMapOfTorMatch
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivMapOfTorMatch
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:20:51.221397+00:00
-- url     : https://prove2.me/theorems/b27aa4d0-b2a9-5cd9-adbd-bc0f1f09fa66
-- title:
--   Equiv Map Of Tor Match
-- statement:
--   Definitions and structural lemmas for Equiv Map Of Tor Match, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivMapOfTorMatch.lean

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_d7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorMatchComp
import Definitions.hex_1a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqAddNsmul
import Definitions.hex_62.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.Poinc.Eq8
end GlobalTheory.Poinc.Eq8


