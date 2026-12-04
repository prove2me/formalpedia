-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.sphericalVector_fixed_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:18:43.706092+00:00
-- url     : https://prove2.me/submissions/52c387ea-16d3-4416-adb8-3a6f77e4edc9

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_f7.hex_b6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchA
import Theorems.hex_69.hex_73.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_rT_apply
import Theorems.hex_84.hex_45.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_characteristic_function_integral_apply
import Theorems.hex_43.hex_ae.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_mem_KGL
import Theorems.hex_a1.hex_89.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_wt_of_mem
import Theorems.hex_d4.hex_2e.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_intM_mul_iff
import Theorems.hex_66.hex_bb.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_intM_tr_iff
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v
namespace CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
theorem _root_.solution (n c : ℕ) : phi0 v n c ∈ fixed (rT v n c) (KGL v n) :=
  mem_fixed.2 fun k hk => funext fun y => by
    rw [rT_apply, wt_of_mem _ hk, one_mul, characteristic_function_integral_apply, characteristic_function_integral_apply, intM_tr_iff,
      intM_mul_iff (mem_KGL.1 hk)]
    classical
    exact if_congr ⟨fun h => h.transpose, fun h => h.transpose⟩ rfl rfl
end CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
