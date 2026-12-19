-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.LiftGrowth.inv_entry_le_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T16:06:29.108648+00:00
-- url     : https://prove2.me/submissions/370fa890-d9a0-4d2e-b38d-2a6ca2bd6a2a

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_29.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashUnnormalizedConstMul
import Definitions.hex_fb.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_RationalGL2InfiniteFiniteFactor
import Definitions.hex_58.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_AdelicLiftHasModerateGrowth
import Theorems.hex_6c.hex_db.Thm_GlobalTheory_HilbertThetaSeries_LiftGrowth_entry_le_norm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_0e.hex_05.Thm_Formalism_L2_Indef_IndefColsR_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_bc.hex_1f.Thm_Formalism_MainNotions_Pk_EvD_toL
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.LiftGrowth
open UpperHalfPlane hiding I
open GlobalTheory.HilbertThetaSeries.SlashCocycle
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertThetaSeries.LiftGrowth
theorem _root_.solution (y : GL (Fin 2) (InfinitePlace F → ℝ)) (i j : Fin 2) (v : InfinitePlace F) :
    |(y⁻¹ : GL (Fin 2) (InfinitePlace F → ℝ)) i j v| ≤ TR.height y := by
  unfold TR.height
  linarith [entry_le_norm (y⁻¹).val i j v, norm_nonneg (TR.toL y.val)]
end GlobalTheory.HilbertThetaSeries.LiftGrowth
