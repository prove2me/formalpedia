-- Prove2me | solution 1 for GlobalTheory.AmpleModel.locus_dual_O1_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:29:19.103187+00:00
-- url     : https://prove2.me/submissions/9b89b950-8590-4f8c-87c1-2bb39b1bbef8

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Theorems.hex_3d.hex_c2.Thm_GlobalTheory_AmpleModel_locus_eq_top_of_dual_pow
import Theorems.hex_99.hex_4c.Thm_GlobalTheory_AmpleModel_isField_global
import Theorems.hex_0c.hex_af.Thm_GlobalTheory_AmpleModel_coord_ne_bot
import Theorems.hex_e5.hex_1d.Thm_GlobalTheory_AmpleModel_coord_ne_top
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AmpleModel
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LBGerm GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}}
variable (K : Type) [Field K] (N : ℕ)
namespace GlobalTheory.AmpleModel
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (t : (lbPow (CechPic.dual (O1 K 1)) n).Sec) : nonzeroLocus t = ⊥ := by
  by_contra ht
  exact coord_ne_top K (locus_eq_top_of_dual_pow (isField_global K 1) (O1_isLB K 1) hn t ht _ (coord_ne_bot K))
end GlobalTheory.AmpleModel
