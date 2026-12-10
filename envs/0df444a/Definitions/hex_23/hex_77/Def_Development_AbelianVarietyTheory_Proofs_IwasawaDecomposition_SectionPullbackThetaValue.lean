-- Prove2me | Definitions.hex_23.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionPullbackThetaValue
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionPullbackThetaValue
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T11:58:36.404487+00:00
-- url     : https://prove2.me/theorems/23779335-0db0-51c4-b5af-918ea2347368
-- title:
--   Section Pullback Theta Value
-- statement:
--   Definitions and structural lemmas for Section Pullback Theta Value, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SectionPullbackThetaValue.lean

import Mathlib
import Definitions.hex_90.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpansAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.RayEv
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RayEv
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusModel
end GlobalTheory.RayEv


