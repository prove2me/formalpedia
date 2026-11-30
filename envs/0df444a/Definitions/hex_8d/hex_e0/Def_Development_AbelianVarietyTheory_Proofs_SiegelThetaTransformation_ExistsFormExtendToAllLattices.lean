-- Prove2me | Definitions.hex_8d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFormExtendToAllLattices
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFormExtendToAllLattices
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:21:25.616377+00:00
-- url     : https://prove2.me/theorems/8de02272-2ed0-52c8-af6d-5bda32293a0e
-- title:
--   Exists Form Extend To All Lattices
-- statement:
--   Definitions and structural lemmas for Exists Form Extend To All Lattices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsFormExtendToAllLattices.lean

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.Dict.Extend
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {X : Data E r}
end GlobalTheory.Dict.Extend


