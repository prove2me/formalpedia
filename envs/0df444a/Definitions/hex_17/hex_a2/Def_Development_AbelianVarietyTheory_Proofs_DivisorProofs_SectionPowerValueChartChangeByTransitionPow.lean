-- Prove2me | Definitions.hex_17.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPowerValueChartChangeByTransitionPow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPowerValueChartChangeByTransitionPow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:52:14.078124+00:00
-- url     : https://prove2.me/theorems/17a2f3b9-918d-5499-af99-54305f2a31ec
-- title:
--   Section Power Value Chart Change By Transition Pow
-- statement:
--   Definitions and structural lemmas for Section Power Value Chart Change By Transition Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionPowerValueChartChangeByTransitionPow.lean

import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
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
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SecValLC
end GlobalTheory.SecValLC


