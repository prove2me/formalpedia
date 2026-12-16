-- Prove2me | Definitions.hex_64.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFunctionRelOfTranslateSectionValues
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFunctionRelOfTranslateSectionValues
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:59:33.332009+00:00
-- url     : https://prove2.me/theorems/644bb889-8f64-5b77-9bb8-504d8c325d6c
-- title:
--   Chart Function Rel Of Translate Section Values
-- statement:
--   Definitions and structural lemmas for Chart Function Rel Of Translate Section Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartFunctionRelOfTranslateSectionValues.lean

import Definitions.hex_6e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageTrQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HeatTrans
end GlobalTheory.HeatTrans


