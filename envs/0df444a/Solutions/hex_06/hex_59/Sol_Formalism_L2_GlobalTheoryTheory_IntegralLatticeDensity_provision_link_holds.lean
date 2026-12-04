-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.provision_link_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:23:16.258005+00:00
-- url     : https://prove2.me/submissions/7a0e1c8a-b53f-4cec-87d5-c5082dd7a3da

import Mathlib
import Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Theorems.hex_a7.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_discrNe
import Theorems.hex_f2.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_eigen_linkage_all_primes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : LinkThetaFamily :=
  fun D C hA hper h => eigen_linkage_all_primes D C hA hper (discrNe D) h
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
