-- Prove2me | Definitions.hex_bf.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechOneCocycleAffineOpenIsCoboundary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechOneCocycleAffineOpenIsCoboundary
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:00:43.043501+00:00
-- url     : https://prove2.me/theorems/bfdb3b5e-a1ce-59f1-bd6b-5ad0ce0bcb9d
-- title:
--   Cech One Cocycle Affine Open Is Coboundary
-- statement:
--   Definitions and structural lemmas for Cech One Cocycle Affine Open Is Coboundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechOneCocycleAffineOpenIsCoboundary.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CechPer
end GlobalTheory.CechPer


