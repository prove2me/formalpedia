-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.sg_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:58:48.519178+00:00
-- url     : https://prove2.me/submissions/0a31c6fa-48d7-4916-b179-0f5fbf5ac671

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_cc.hex_82.Thm_Formalism_L2_KerInert_AlgP_semiChar_mem
import Theorems.hex_66.hex_66.Thm_Formalism_L2_Th1_F_sgStarFixed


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
theorem _root_.solution (L : PeriodPair) {ω : ℂ} (hω : ω ∈ L.lattice) (z : ℂ) :
    opU L ω (sgStar L) z = (semiChar L ω)⁻¹ * sgStar L z := by
  have h := sgStarFixed L ω z hω
  have hne := (semiChar_mem L ω).2
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
end Formalism.L2.KerInert.AlgP
