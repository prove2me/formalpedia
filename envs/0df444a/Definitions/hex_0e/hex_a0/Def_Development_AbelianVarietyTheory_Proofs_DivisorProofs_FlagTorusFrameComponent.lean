-- Prove2me | Definitions.hex_0e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameComponent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameComponent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:18:26.927482+00:00
-- url     : https://prove2.me/theorems/0ea0d640-7264-5256-a0fb-9539ce79eda4
-- title:
--   Flag Torus Frame Component
-- statement:
--   Definitions and structural lemmas for Flag Torus Frame Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagTorusFrameComponent.lean

import Mathlib
import Definitions.hex_25.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerGeoHom
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenFrame
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentFramePermutation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ShFam.Cell
end GlobalTheory.ShFam.Cell


