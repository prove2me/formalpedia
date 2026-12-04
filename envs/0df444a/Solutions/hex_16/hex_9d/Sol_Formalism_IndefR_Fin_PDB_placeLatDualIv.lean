-- Prove2me | solution 1 for Formalism.IndefR.Fin.PDB.placeLatDualIv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:38:09.260609+00:00
-- url     : https://prove2.me/submissions/7415f0cd-ecaa-4f97-ad45-a2cdf49ff32d

import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_f3.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCoreApprox
import Definitions.hex_f4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBIv
import Theorems.hex_1e.hex_ae.Thm_Formalism_IndefR_Fin_PDB_exists_finset_half_decomp
import Theorems.hex_26.hex_a9.Thm_Formalism_IndefR_Fin_PDB_upper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.PDB
theorem _root_.solution (D : D7) : PlaceLatDualIv D := by
  intro ψ _ S T ΛS ΛT hS hT P e _ k hk e₁ _
  obtain ⟨c', hc', hup⟩ := upper hS hT
  exact exists_finset_half_decomp hS hT hc' hup k hk e₁
end Formalism.IndefR.Fin.PDB
