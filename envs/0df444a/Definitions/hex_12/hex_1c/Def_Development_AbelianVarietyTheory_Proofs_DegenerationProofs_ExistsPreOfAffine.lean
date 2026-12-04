-- Prove2me | Definitions.hex_12.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPreOfAffine
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPreOfAffine
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:11:57.363176+00:00
-- url     : https://prove2.me/theorems/121c2038-33c1-560f-833f-01f9c3bd2495
-- title:
--   Exists Pre Of Affine
-- statement:
--   Definitions and structural lemmas for Exists Pre Of Affine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPreOfAffine.lean

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsFractionRingR
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.ZH.PreInh
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
end GlobalTheory.ZH.PreInh
end


