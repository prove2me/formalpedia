-- Prove2me | Definitions.hex_0f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeTheoremPicardGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeTheoremPicardGroup
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T09:40:52.000101+00:00
-- url     : https://prove2.me/theorems/0f5cd2e0-27ef-5ef0-a81e-cd124adf8bf8
-- title:
--   Cube Theorem Picard Group
-- statement:
--   Definitions and structural lemmas for Cube Theorem Picard Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeTheoremPicardGroup.lean

import Mathlib
import Definitions.hex_0d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffOfSec
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
noncomputable section
namespace GlobalTheory.CubeThm
variable {S : Scheme.{0}} (B : Over S) [GrpObj B] [IsCommMonObj B]
end GlobalTheory.CubeThm


