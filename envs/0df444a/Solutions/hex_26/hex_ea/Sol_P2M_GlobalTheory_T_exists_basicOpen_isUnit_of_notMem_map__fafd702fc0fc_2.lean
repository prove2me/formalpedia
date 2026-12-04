-- Prove2me | solution 2 for P2M_GlobalTheory_T_exists_basicOpen_isUnit_of_notMem_map__fafd702fc0fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:08:15.706879+00:00
-- url     : https://prove2.me/submissions/0644869c-f84d-4587-abaf-0525dd32a1ed

import Mathlib
import Definitions.hex_cc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenIsUnitOfNotMemMap
import Mathlib
import Definitions.hex_42.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenIsUnitOfNotMemMapStatement
import Theorems.hex_a0.hex_ad.Thm_GlobalTheory_exists_basicOpen_isUnit_of_notMem_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Type) [CommRing S] (f₀ : S) (q : Ideal S), q.IsPrime → f₀ ∉ q → ∀ (J : Type) [Finite J] (m : J → Localization.Away f₀), (∀ i, m i ∉ Ideal.map (algebraMap S (Localization.Away f₀)) q) → ∃ f : S, f ∉ q ∧ ∃ φ : Localization.Away f₀ →ₐ[S] Localization.Away f, ∀ i, IsUnit (φ (m i)) := by
  first | exact @GlobalTheory.exists_basicOpen_isUnit_of_notMem_map | exact GlobalTheory.exists_basicOpen_isUnit_of_notMem_map | (intros; apply GlobalTheory.exists_basicOpen_isUnit_of_notMem_map <;> assumption)
end _root_.GlobalTheory.T
