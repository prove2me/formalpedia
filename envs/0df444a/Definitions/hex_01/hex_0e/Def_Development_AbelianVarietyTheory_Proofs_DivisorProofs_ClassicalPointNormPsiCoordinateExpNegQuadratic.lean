-- Prove2me | Definitions.hex_01.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassicalPointNormPsiCoordinateExpNegQuadratic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassicalPointNormPsiCoordinateExpNegQuadratic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:08:40.86896+00:00
-- url     : https://prove2.me/theorems/010e3c43-a250-5a76-973a-63ef199fae6d
-- title:
--   Classical Point Norm Psi Coordinate Exp Neg Quadratic
-- statement:
--   Definitions and structural lemmas for Classical Point Norm Psi Coordinate Exp Neg Quadratic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassicalPointNormPsiCoordinateExpNegQuadratic.lean

import Mathlib
import Definitions.hex_6a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteLocalBaseAtClosedPointGroupImports
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPelUnifPsiCoord
import Definitions.hex_ab.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiValueFractionRingOfPsiCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.Poinc.TestAtPt
end GlobalTheory.Poinc.TestAtPt


