-- Prove2me | solution 1 for GlobalTheory.T.completion_normal_of_unramified
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:14:01.661311+00:00
-- url     : https://prove2.me/submissions/fced6368-3295-458e-ad54-476d0a750c2b

import Mathlib
import Definitions.hex_a9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionNormalOfUnramified
import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ab.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionNormalOfUnramifiedStatement
import Theorems.hex_9a.hex_60.Thm_GlobalTheory_EtaleCompletionCharZero_completion_isDomain_and_isIntegrallyClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (D T : Type) [CommRing D] [IsDomain D] [IsLocalRing D] [IsIntegrallyClosed D] [CharZero D] [Algebra.EssFiniteType ℤ D] [CommRing T] [IsLocalRing T] (h : D →+* T), IsNoetherianRing T → IsLocalHom h → h.Flat → (maximalIdeal D).map h = maximalIdeal T → ((residue T).comp h).Finite → ((residue T).comp h).FormallyUnramified → IsDomain (AdicCompletion (maximalIdeal T) T) ∧ IsIntegrallyClosed (AdicCompletion (maximalIdeal T) T) := by
  first | exact @GlobalTheory.EtaleCompletionCharZero.completion_isDomain_and_isIntegrallyClosed | exact GlobalTheory.EtaleCompletionCharZero.completion_isDomain_and_isIntegrallyClosed | (intros; apply GlobalTheory.EtaleCompletionCharZero.completion_isDomain_and_isIntegrallyClosed <;> assumption)
