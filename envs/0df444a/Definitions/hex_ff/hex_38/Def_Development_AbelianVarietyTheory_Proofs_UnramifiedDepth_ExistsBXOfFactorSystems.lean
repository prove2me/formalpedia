-- Prove2me | Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsBXOfFactorSystems
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsBXOfFactorSystems
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-25T16:36:51.65694+00:00
-- url     : https://prove2.me/theorems/ff38d5b6-3a40-470d-b342-0b4d98215e20
-- title:
--   Exists BXOf Factor Systems
-- statement:
--   Definitions and structural lemmas for Exists BXOf Factor Systems, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsBXOfFactorSystems.lean

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
section GroupIdentities
variable {M : Type} [CommGroup M]
end GroupIdentities
end GlobalTheory


