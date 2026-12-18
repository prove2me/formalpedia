-- Prove2me | Definitions.hex_13.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDegreePolynomialMapEqCharpolyRatio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDegreePolynomialMapEqCharpolyRatio
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:24:50.964259+00:00
-- url     : https://prove2.me/theorems/13b04406-50a7-5a66-8f29-a1b833cdbd33
-- title:
--   Abelian Variety Degree Polynomial Map Eq Charpoly Ratio
-- statement:
--   Definitions and structural lemmas for Abelian Variety Degree Polynomial Map Eq Charpoly Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyDegreePolynomialMapEqCharpolyRatio.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicNormDegreeEqPadicNormDetTateModuleStatement
import Definitions.hex_ac.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetAevalEqProdArootsCharpolyStatement
import Definitions.hex_20.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNormProdAevalEq
import Definitions.hex_ef.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativePolynomialFunctionEqNormFormStatement
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomDegreeIntegerCombinationIsHomogeneousStatement
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyCompIffAndDegreeMulStatement
import Definitions.hex_7a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDimStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AV.AbVar
end GlobalTheory.AV.AbVar


