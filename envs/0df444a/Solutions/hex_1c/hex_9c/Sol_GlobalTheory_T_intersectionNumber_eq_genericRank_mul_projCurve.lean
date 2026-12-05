-- Prove2me | solution 1 for GlobalTheory.T.intersectionNumber_eq_genericRank_mul_projCurve
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:52:19.204715+00:00
-- url     : https://prove2.me/submissions/d915b194-728a-4bb6-850b-0c046bfead0e

import Mathlib
import Definitions.hex_d4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberEqGenericRankMulProjCurve
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_a1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberEqGenericRankMulProjCurveStatement
import Theorems.hex_38.hex_f6.Thm_GlobalTheory_VB_interNum_one_eq_genRank_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
set_option maxHeartbeats 1000000
theorem solution : ∀ (κ : Type) [Field κ] (Z : Scheme.{0}) [IsIntegral Z] [Algebra κ Γ(Z, ⊤)], IsProjOver (strHom κ Z) → topologicalKrullDim Z = 1 → ∀ (G : Z.Modules) [GlobalTheory.QCoh.IsFiniteQC G] (N : LB Z), N.IsLB → interNum κ G ![N] = (GlobalTheory.VB.genRank G : ℤ) * interNum κ (structureModule Z) ![N] := by
  first | exact @GlobalTheory.VB.interNum_one_eq_genRank_mul | exact GlobalTheory.VB.interNum_one_eq_genRank_mul | (intros; apply GlobalTheory.VB.interNum_one_eq_genRank_mul <;> assumption)
