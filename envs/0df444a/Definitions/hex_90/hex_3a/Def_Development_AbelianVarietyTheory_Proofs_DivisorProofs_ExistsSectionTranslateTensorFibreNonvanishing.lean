-- Prove2me | Definitions.hex_90.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTranslateTensorFibreNonvanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTranslateTensorFibreNonvanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:26:12.486806+00:00
-- url     : https://prove2.me/theorems/903af49f-5d5e-5156-a4ce-e24226082155
-- title:
--   Exists Section Translate Tensor Fibre Nonvanishing
-- statement:
--   Definitions and structural lemmas for Exists Section Translate Tensor Fibre Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionTranslateTensorFibreNonvanishing.lean

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTwistNonvanishingRationalPointStatement
import Definitions.hex_33.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingTwistedSectionsDescendFieldExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.TwistFibreGen
end GlobalTheory.TwistFibreGen


