-- Prove2me | solution 1 for Formalism.IndefR.Fin.PDA.AA_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:21.095498+00:00
-- url     : https://prove2.me/submissions/fe96f3ea-91d8-4cab-a7a2-79decc311461

import Definitions.hex_2f.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PairingRankOneMemInverseDifferent
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_7c.hex_ab.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_GlobalDualOfBasis
import Theorems.hex_ac.hex_64.Thm_Formalism_IndefR_Fin_PDA_xi_AA_AAbar
import Theorems.hex_71.hex_0f.Thm_P2M_Formalism_IndefR_Fin_PDA_dual_ne_zero__1c5ce5dc81a9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDA
open Formalism.IndefR.Fin Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.PDA
theorem _root_.solution : D.host.AA ≠ 0 := by
  intro h0
  have h := xi_AA_AAbar (D := D)
  rw [h0, mul_zero, zero_mul] at h
  exact dual_ne_zero' h.symm
end Formalism.IndefR.Fin.PDA
