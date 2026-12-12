-- Prove2me | Definitions.hex_86.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianOfIsGrpPullbackSquareStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianOfIsGrpPullbackSquareStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:24:25.239011+00:00
-- url     : https://prove2.me/theorems/8664c35d-1d05-592f-853e-d585472d1e44
-- title:
--   Is Semi Abelian Of Is Grp Pullback Square Statement
-- statement:
--   Definitions and structural lemmas for Is Semi Abelian Of Is Grp Pullback Square Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSemiAbelianOfIsGrpPullbackSquareStatement.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianOfIsGrpPullbackSquare
import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


