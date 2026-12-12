-- Prove2me | Definitions.hex_ae.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianOfFieldExtensionPullbackProper
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianOfFieldExtensionPullbackProper
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:16:50.189502+00:00
-- url     : https://prove2.me/theorems/aeeb3eca-02e5-57df-bdb2-a03ad085db58
-- title:
--   Abelian Of Field Extension Pullback Proper
-- statement:
--   Definitions and structural lemmas for Abelian Of Field Extension Pullback Proper, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianOfFieldExtensionPullbackProper.lean

import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc
namespace GlobalTheory.Mum.GenDesc
end GlobalTheory.Mum.GenDesc


