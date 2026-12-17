-- Prove2me | solution 2 for GlobalTheory.T.injective_of_finite_of_ringKrullDim_eq_localDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:31:05.963946+00:00
-- url     : https://prove2.me/submissions/23037226-fc1d-4101-afa2-14c732b01ad6

import Mathlib
import Definitions.hex_6a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfFiniteOfRingKrullDimEqLocalDomain
import Mathlib
import Definitions.hex_80.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfFiniteOfRingKrullDimEqLocalDomainStatement
import Theorems.hex_c2.hex_18.Thm_GlobalTheory_injective_of_finite_of_ringKrullDim_eq_of_local_domain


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B R : Type) [CommRing B] [IsDomain B] [IsLocalRing B] [IsNoetherianRing B] [CommRing R] [IsLocalRing R] (ψ : B →+* R), ψ.Finite → ringKrullDim R = ringKrullDim B → Function.Injective ψ := by
  first | exact @GlobalTheory.injective_of_finite_of_ringKrullDim_eq_of_local_domain | exact GlobalTheory.injective_of_finite_of_ringKrullDim_eq_of_local_domain | (intros; apply GlobalTheory.injective_of_finite_of_ringKrullDim_eq_of_local_domain <;> assumption)
end _root_.GlobalTheory.T
