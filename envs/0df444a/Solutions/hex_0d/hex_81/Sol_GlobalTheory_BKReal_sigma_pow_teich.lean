-- Prove2me | solution 1 for GlobalTheory.BKReal.sigma_pow_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:32.402657+00:00
-- url     : https://prove2.me/submissions/1932650d-5436-462c-a048-e0d773c765f8

import Mathlib
import Definitions.hex_49.hex_d2.Def_ReciprocityTheory_AdicCompleteness_IsAdicCompleteComapConstantCoeff
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Definitions.hex_dc.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsPolynomialSubMem
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAdicCompleteOfPowLe
import Theorems.hex_5e.hex_f1.Thm_GlobalTheory_BKReal_coeff_sigma_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable (l : ℕ) [hl : Fact l.Prime] (a : ℕ)
variable [NeZero a]
namespace GlobalTheory.BKReal
theorem _root_.solution (k : ℕ) (x : Fq l a) :
    (sigma l a ^ k) (WittVector.teichmuller l x) = WittVector.teichmuller l x ^ l ^ k := by
  rw [← map_pow]
  refine WittVector.ext fun n => ?_
  rw [coeff_sigma_pow]
  rcases n with _ | n
  · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos, WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos,
      zero_pow (pow_pos hl.out.pos k).ne']
end GlobalTheory.BKReal
