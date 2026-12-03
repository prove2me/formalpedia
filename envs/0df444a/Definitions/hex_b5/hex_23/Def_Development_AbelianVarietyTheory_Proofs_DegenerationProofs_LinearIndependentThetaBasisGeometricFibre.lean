-- Prove2me | Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearIndependentThetaBasisGeometricFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearIndependentThetaBasisGeometricFibre
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T08:15:12.39996+00:00
-- url     : https://prove2.me/theorems/b523dd46-04db-56e1-883f-51ec48120172
-- title:
--   Linear Independent Theta Basis Geometric Fibre
-- statement:
--   Definitions and structural lemmas for Linear Independent Theta Basis Geometric Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/LinearIndependentThetaBasisGeometricFibre.lean

import Mathlib
import Definitions.hex_8d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KfBijective
import Definitions.hex_d8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleAdaptedBasisLinkMatrix
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniversalBasisMoveBaseChange
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite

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
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.UT GlobalTheory.ZH.ClassWeight
noncomputable section
namespace GlobalTheory.ZH.FibreIndep
open GlobalTheory.VVRank GlobalTheory.UnivBasisMove
end GlobalTheory.ZH.FibreIndep
end


