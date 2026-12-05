-- Prove2me | solution 1 for GlobalTheory.T.completion_unramified_normal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:10:55.95928+00:00
-- url     : https://prove2.me/submissions/8ca3ec6d-25cd-423c-b137-f6d1d43085eb

import Mathlib
import Definitions.hex_26.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionUnramifiedNormal
import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_96.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionUnramifiedNormalStatement
import Theorems.hex_5f.hex_5e.Thm_GlobalTheory_EtaleCompletionNormal_isDomain_and_isIntegrallyClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
theorem solution : ∀ (D E : Type) [CommRing D] [IsDomain D] [IsLocalRing D] [CommRing E] [IsLocalRing E] (h : D →+* E), IsNoetherianRing D → IsDomain (AdicCompletion (IsLocalRing.maximalIdeal D) D) → IsIntegrallyClosed (AdicCompletion (IsLocalRing.maximalIdeal D) D) → IsNoetherianRing E → IsAdicComplete (IsLocalRing.maximalIdeal E) E → IsLocalHom h → GlobalTheory.Toroidal.IsEtaleCompletion h → ((IsLocalRing.residue E).comp h).FormallyUnramified → IsDomain E ∧ IsIntegrallyClosed E := by
  first | exact @GlobalTheory.EtaleCompletionNormal.isDomain_and_isIntegrallyClosed | exact GlobalTheory.EtaleCompletionNormal.isDomain_and_isIntegrallyClosed | (intros; apply GlobalTheory.EtaleCompletionNormal.isDomain_and_isIntegrallyClosed <;> assumption)
