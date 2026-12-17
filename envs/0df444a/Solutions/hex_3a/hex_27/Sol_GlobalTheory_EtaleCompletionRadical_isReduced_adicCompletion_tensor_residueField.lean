-- Prove2me | solution 1 for GlobalTheory.EtaleCompletionRadical.isReduced_adicCompletion_tensor_residueField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:24:27.911868+00:00
-- url     : https://prove2.me/submissions/9dd6c15c-e5e3-4c58-acc6-dd59074ce0f7

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEtaleOfIsEtaleCompletion
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedEquationPullbackEtaleOverAffineSpace
import Definitions.hex_1f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeomRegFibAdicCompletionOfEssFiniteTypeInt
import Definitions.hex_6c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QeRingOfFiniteTypeInt
import Definitions.hex_d0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedAdicCompletionTensorResidueField
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d4.hex_78.Thm_GlobalTheory_GeomRegFibTransport_geomRegFib_adicCompletion_of_essFiniteType_int
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ac.hex_88.Thm_GlobalTheory_qeRing_of_finiteType_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
open GlobalTheory GlobalTheory.EtaleCompletionRadical
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.EtaleCompletionRadical
theorem _root_.solution (A : Type) [CommRing A] [IsLocalRing A]
    [Algebra.EssFiniteType ℤ A] (P : Ideal A) [P.IsPrime] :
    _root_.IsReduced (AdicCompletion (maximalIdeal A) A ⊗[A] P.ResidueField) := by
  have h := GlobalTheory.GeomRegFibTransport.geomRegFib_adicCompletion_of_essFiniteType_int
    GlobalTheory.qeRing_of_finiteType_int A P P.ResidueField (IntermediateField.fg_of_noetherian _)
  obtain ⟨-, hreg⟩ := h
  refine isReduced_ofLocalizationMaximal _ fun Q hQ => ?_
  haveI := hreg Q
  infer_instance
end GlobalTheory.EtaleCompletionRadical
