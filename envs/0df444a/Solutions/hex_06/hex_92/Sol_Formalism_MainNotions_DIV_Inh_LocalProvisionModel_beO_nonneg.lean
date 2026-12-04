-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.LocalProvisionModel.beO_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:46:40.21464+00:00
-- url     : https://prove2.me/submissions/0ae76d7e-9c00-4e6a-928d-cc1022409713

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Theorems.hex_52.hex_3c.Thm_Formalism_MainNotions_DIV_Inh_LocalProvisionModel_beO_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.MainNotions.ModuliIntegralCharts NumberField
open Formalism.MainNotions.DIV.Inh.LocalProvisionModel
variable (D : D7)
namespace Formalism.MainNotions.DIV.Inh.LocalProvisionModel
theorem _root_.solution (a : 𝓞 D.host.E) : 0 ≤ beO D a a := by
  rw [beO_self]
  exact Finset.sum_nonneg fun σ _ => Complex.normSq_nonneg _
end Formalism.MainNotions.DIV.Inh.LocalProvisionModel
