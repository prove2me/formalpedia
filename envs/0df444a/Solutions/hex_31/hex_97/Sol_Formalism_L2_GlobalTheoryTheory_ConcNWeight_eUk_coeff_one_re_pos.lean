-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcNWeight.eUk_coeff_one_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:46:21.199033+00:00
-- url     : https://prove2.me/submissions/c7770874-5d95-4df9-a3c2-d6a9b40ebc46

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_4a.hex_0a.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropertyWOfEstimates
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_c8.hex_0c.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNWeight
import Theorems.hex_b3.hex_6a.Thm_Formalism_L2_GlobalTheoryTheory_ConcNWeight_eU_coeff_one_re_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcNWeight
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.factG
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.neZeroG
namespace Formalism.L2.GlobalTheoryTheory.ConcNWeight
theorem _root_.solution {D : D7} (k : Fin 2) (ψ₀ : AddChar (ZMod (D.host.g k)) ℂ) :
    0 < ((eUk D k ψ₀).coeff 1).re := by
  exact eU_coeff_one_re_pos (D.host.g k) D.R.r ψ₀
end Formalism.L2.GlobalTheoryTheory.ConcNWeight
