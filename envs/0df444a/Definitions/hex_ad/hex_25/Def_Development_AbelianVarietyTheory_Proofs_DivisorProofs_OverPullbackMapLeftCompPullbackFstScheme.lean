-- Prove2me | Definitions.hex_ad.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OverPullbackMapLeftCompPullbackFstScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OverPullbackMapLeftCompPullbackFstScheme
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:56:51.385486+00:00
-- url     : https://prove2.me/theorems/ad259772-3ba9-50d5-bf9e-853f5c68cce4
-- title:
--   Over Pullback Map Left Comp Pullback Fst Scheme
-- statement:
--   Definitions and structural lemmas for Over Pullback Map Left Comp Pullback Fst Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OverPullbackMapLeftCompPullbackFstScheme.lean

import Mathlib
import Definitions.hex_a6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnifAfterFin
import Definitions.hex_9d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8invTranspose
import Definitions.hex_c9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegCompData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.E8Ring
noncomputable section
namespace GlobalTheory.Mum
end GlobalTheory.Mum


