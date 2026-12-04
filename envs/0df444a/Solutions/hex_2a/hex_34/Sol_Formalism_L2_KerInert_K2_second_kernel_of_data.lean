-- Prove2me | solution 1 for Formalism.L2.KerInert.K2.second_kernel_of_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:19.961515+00:00
-- url     : https://prove2.me/submissions/fa7fc994-c90b-4a1f-9093-06c37b66bbfd

import Definitions.hex_01.hex_c5.Def_Formalism_LocalToGlobal_InertKernelTheory_K2OfAgreements
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
import Theorems.hex_e7.hex_12.Thm_Formalism_L2_KerInert_K2_tieChain_of_K
import Theorems.hex_a2.hex_26.Thm_Formalism_L2_KerInert_K2_second_kernel_nonzero_unit
import Theorems.hex_84.hex_4a.Thm_Formalism_L2_KerInert_K2_recSum_recOf
import Theorems.hex_c6.hex_19.Thm_Formalism_L2_KerInert_K2_tieRat_recOf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K2
variable {p : ℕ} [Fact p.Prime] {X : Sys p}
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc0 : G.Consts} {Dx : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc0 Dx cX}
namespace Formalism.L2.KerInert.K2
theorem _root_.solution : K2OfParams := by
  intro D L hT Gi Gl Kc0 Dx cX ex t Tw u μ p _ X Y ι σ cmp Rd e Sr hm hK hC hRd hCl hSer hDel hSp
  have hR := tieRat_recOf X Y t Tw u μ ι σ cmp Rd e Sr hK
  exact second_kernel_nonzero_unit D p X Y _ (tieChain_of_K _ hC hR) hR
    (recSum_recOf X Y t Tw u μ ι σ cmp Rd e Sr hm) hRd hCl hSer hDel hSp
end Formalism.L2.KerInert.K2
