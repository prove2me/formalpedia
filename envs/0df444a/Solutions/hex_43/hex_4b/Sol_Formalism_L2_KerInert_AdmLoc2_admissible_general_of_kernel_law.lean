-- Prove2me | solution 1 for Formalism.L2.KerInert.AdmLoc2.admissible_general_of_kernel_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:03:22.708136+00:00
-- url     : https://prove2.me/submissions/23952e83-82db-40f0-8f6c-6abbf82b722a

import Definitions.hex_49.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_38.hex_e0.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelCoupled
import Definitions.hex_27.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_LatticeShapeMiddleHolds
import Definitions.hex_9f.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FirstKernelSmallOfFrameTwist
import Definitions.hex_e0.hex_9b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleEntriesOfKernelLaw
import Theorems.hex_16.hex_8c.Thm_Formalism_L2_KerInert_AdmLoc2_admissible_stabilizer_of_law
import Theorems.hex_b3.hex_2b.Thm_Formalism_L2_G_Pend_invariance_iff_additive_maps_exist
import Theorems.hex_5e.hex_d6.Thm_Formalism_L2_G_Pend_up_down_adjoint
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_8d.hex_75.Thm_Formalism_L2_KerInert_admissible_all_levels
import Theorems.hex_3e.hex_ab.Thm_Formalism_L2_KerInert_admissible_eleventh_inert
import Theorems.hex_c9.hex_80.Thm_Formalism_L2_KerInert_admissible_second_inert
import Theorems.hex_d5.hex_8c.Thm_Formalism_L2_PairingIndexBounds_Ent_pending_tuple_admissible
import Theorems.hex_d9.hex_6e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_positivity_condition_holds
import Theorems.hex_47.hex_6b.Thm_Formalism_MainNotions_G_CountingStatementReduction_positivity_condition_holds
import Theorems.hex_86.hex_61.Thm_Formalism_MainNotions_G_GLWeightTheory_positivity_condition_holds
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.AdmLoc2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.PairingIndexBounds.F
open Formalism.L2.KerInert.AdmLoc (pendG CurveIn XiIn)
namespace Formalism.L2.KerInert.AdmLoc2
theorem _root_.solution (hK1 : Formalism.L2.KerInert.KGLt.TranslatesOfInertKernelAtPlace) : AdmGen2 := by
  intro D p _ X _ E hfin hst g hLT pos fd cc δ B χ lam SS cl Ξ₀ muT hC hK hXi hLaw h3b h4
  obtain ⟨h5, hAt, hin, hW, hcc, hδ, hχ, hlam, hLam⟩ := hC
  obtain ⟨hA, hcl, hXa, hS, ρ, hLP, hMI, hFL⟩ := hK
  obtain ⟨h2, h2b, h3⟩ := hK1 D p h5 X E hfin hst g hLT pos fd cc δ B χ lam SS cl Ξ₀ muT ρ
    hAt hin hW hcc hδ hχ hlam hLam hA hcl hXa hS hLP hMI hFL
  refine ⟨Formalism.MainNotions.FormalGroupSystem.Pf.positivity_condition_holds D, h2, h2b, ?_, h3, h3b, h4, ?_, ?_, Formalism.L2.G.Pend.up_down_adjoint D X _,
    Formalism.L2.PairingIndexBounds.Ent.pending_tuple_admissible X E hfin hst hLT pos _ D, Formalism.L2.KerInert.admissible_all_levels D p X, ?_⟩
  · exact Formalism.L2.KerInert.admissible_second_inert D cc δ p g hLT hAt h5 hin hW X _ rfl
  · exact (invariance_iff_additive_maps_exist X E hfin hst hLT pos _ D).2 hXi
  · exact admissible_stabilizer_of_law X E.toCEmb hfin hst (beLT hLT) D _ hLaw
  · exact Formalism.L2.KerInert.admissible_eleventh_inert D cc δ p g hLT hAt h5 hin hW X _ rfl
end Formalism.L2.KerInert.AdmLoc2
