-- Prove2me | solution 1 for Formalism.L2.Pj.phiC_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:56:19.78661+00:00
-- url     : https://prove2.me/submissions/20d13e80-9b26-4a73-8a1c-f6095b681970

import Definitions.hex_48.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_ResChPrime
import Definitions.hex_89.hex_0a.Def_Formalism_LocalToGlobal_ProjectiveLattices_PhiSetPullSub
import Theorems.hex_d3.hex_3f.Thm_Formalism_L2_Pj_pullS_symm
import Theorems.hex_16.hex_2d.Thm_Formalism_L2_Pj_phiC_eq_sInf
import Theorems.hex_d8.hex_f6.Thm_Formalism_L2_Pj_phiSet_pull_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {E : Type} [Field E] [NumberField E] {Y Y' : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
  [AddCommGroup Y'] [Module (𝓞 E) Y']
namespace Formalism.L2.Pj
theorem _root_.solution (cj : E → E) (e : Y ≃ₗ[𝓞 E] Y') (b : ModuliIntegralCharts.SymB cj Y') :
    ModuliIntegralCharts.phiC cj (pullS cj e b) = ModuliIntegralCharts.phiC cj b := by
  rw [phiC_eq_sInf, phiC_eq_sInf]; congr 1
  refine (phiSet_pull_sub cj e b).antisymm ?_
  have h := phiSet_pull_sub cj e.symm (pullS cj e b)
  rwa [pullS_symm] at h
end Formalism.L2.Pj
