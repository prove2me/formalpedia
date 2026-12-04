-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.sg_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:44:55.117327+00:00
-- url     : https://prove2.me/submissions/3f8478f6-67b1-44de-999b-75983ac9dc6b

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_27.hex_4b.Thm_Formalism_L2_KerInert_AlgP_coeff0_taylor0
import Theorems.hex_76.hex_75.Thm_Formalism_L2_KerInert_AlgP_coeff1_taylor0
import Theorems.hex_c0.hex_9a.Thm_Formalism_L2_Th1_F_Taylor_taylor0_const
import Theorems.hex_62.hex_32.Thm_Formalism_L2_Th1_F_Taylor_taylor0_mul
import Theorems.hex_dd.hex_e7.Thm_Formalism_L2_Th1_F_sgStarBasic
import Theorems.hex_fd.hex_34.Thm_Formalism_L2_Th1_F_taylorDeriv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (L : PeriodPair) :
    PowerSeries.coeff 0 (taylor0 (sgStar L)) = 0 ∧ PowerSeries.coeff 1 (taylor0 (sgStar L)) = 1 ∧
    PowerSeries.coeff 2 (taylor0 (sgStar L)) = 0 := by
  have hsd := sgStarBasic L
  have hsA : AnalyticAt ℂ (sgStar L) 0 := hsd.1.analyticAt 0
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff0_taylor0]
    exact (hsd.2.2.1 0).2 (zero_mem _)
  · rw [coeff1_taylor0]
    exact hsd.2.2.2.1
  · have h1 := taylorDeriv.2.1 (sgStar L) (-1) hsA
    have e : (fun z => sgStar L ((-1) * z)) = fun z => (-1 : ℂ) * sgStar L z := by
      funext z
      rw [neg_one_mul, hsd.2.1, neg_one_mul]
    rw [e, Taylor.taylor0_mul (f := fun _ => (-1 : ℂ)) (g := sgStar L) analyticAt_const hsA,
      Taylor.taylor0_const] at h1
    have h2 := congrArg (PowerSeries.coeff 2) h1
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale] at h2
    linear_combination (-1 / 2 : ℂ) * h2
end Formalism.L2.KerInert.AlgP
