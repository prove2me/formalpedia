-- Prove2me | solution 1 for Formalism.L2.KerInert.Jet.int_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:41:57.813162+00:00
-- url     : https://prove2.me/submissions/0610fb3f-ed5a-4aa5-8b1d-b38b92ad9498

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Jet
open MvPowerSeries Finset
variable {K : Type*} [Field K] (R : Subring K)
namespace Formalism.L2.KerInert.Jet
theorem _root_.solution {φ : PowerSeries K} (h1 : PowerSeries.constantCoeff φ = 1)
    (hφ : ∀ n, PowerSeries.coeff n φ ∈ R) : ∀ n, PowerSeries.coeff n φ⁻¹ ∈ R := by
  intro n
  induction' n using Nat.strong_induction_on with n ih
  rw [PowerSeries.coeff_inv, h1, inv_one]
  split_ifs
  · exact R.one_mem
  · rw [neg_mul, one_mul]
    refine R.neg_mem (R.sum_mem (fun x _ => ?_))
    split_ifs with hx
    · exact R.mul_mem (hφ _) (ih _ hx)
    · exact R.zero_mem
end Formalism.L2.KerInert.Jet
