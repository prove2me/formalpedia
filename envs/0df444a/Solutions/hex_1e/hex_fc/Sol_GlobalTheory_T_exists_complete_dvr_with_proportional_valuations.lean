-- Prove2me | solution 1 for GlobalTheory.T.exists_complete_dvr_with_proportional_valuations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:38:15.943157+00:00
-- url     : https://prove2.me/submissions/c251ae96-c662-45e9-b846-34877ed86cb2

import Mathlib
import Definitions.hex_f9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrWithProportionalValuations
import Mathlib
import Definitions.hex_6e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCdvrDominating
import Definitions.hex_19.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrWithProportionalValuationsStatement
import Theorems.hex_fc.hex_d7.Thm_GlobalTheory_PropDvr_exists_cdvr_proportional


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [CharZero R] (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V), Irreducible ϖ → ∀ ψ : R →+* V, IsLocalHom ψ → ∀ (I : Type) [Finite I] (a : I → R) (k : I → ℕ), (∀ i, Associated (ψ (a i)) (ϖ ^ k i)) → ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (ϖ' : W) (ψ' : R →+* W) (m m' : ℕ) (k' : I → ℕ), IsAdicComplete (maximalIdeal W) W ∧ Irreducible ϖ' ∧ Function.Injective ψ' ∧ IsLocalHom ψ' ∧ 1 ≤ m ∧ 1 ≤ m' ∧ ∀ i, Associated (ψ' (a i)) (ϖ' ^ k' i) ∧ m * k' i = m' * k i := by
  first | exact @GlobalTheory.PropDvr.exists_cdvr_proportional | exact GlobalTheory.PropDvr.exists_cdvr_proportional | (intros; apply GlobalTheory.PropDvr.exists_cdvr_proportional <;> assumption)
end _root_.GlobalTheory.T
