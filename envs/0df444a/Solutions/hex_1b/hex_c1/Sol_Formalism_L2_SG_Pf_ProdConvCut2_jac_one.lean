-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdConvCut2.jac_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:32:18.87898+00:00
-- url     : https://prove2.me/submissions/ed66b93c-bd08-44d4-9fc9-3c9c32d4ca19

import Mathlib
import Definitions.hex_bf.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdConvOfVolLocPos
import Definitions.hex_24.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdFull
import Definitions.hex_c4.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValDiffProd
import Definitions.hex_88.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnramifiedFactorEqOne
import Theorems.hex_5e.hex_8c.Thm_Formalism_L2_SG_Pf_ProdConvCut2_absV_prod
import Theorems.hex_cb.hex_e4.Thm_Formalism_L2_SG_Pf_ProdConvCut2_absV_alp_one
import Theorems.hex_a7.hex_18.Thm_Formalism_L2_SG_Pf_NcVal_VolOrdW_absV_pow
import Theorems.hex_4d.hex_31.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_BM_absV_prod
import Theorems.hex_11.hex_be.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdConvCut2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.Pf.NcVal
  Formalism.L2.SG.Pf.NcVal.VolOrdW Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Formalism.L2.SG.TypedSets
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
variable {X} {ψ}
namespace Formalism.L2.SG.Pf.ProdConvCut2
theorem _root_.solution {v : PlX X} (hv : ¬ TypAt X v) (h1 : absV v (dV v) = 1) : jacX X v = 1 := by
  unfold jacX jacS
  refine Finset.prod_eq_one fun l _ => ?_
  rw [if_neg hv, mul_one, absV_prod]
  rw [Finset.prod_eq_one fun i _ => by rw [absV_pow, absV_alp_one v h1, one_pow]]
  norm_num
end Formalism.L2.SG.Pf.ProdConvCut2
