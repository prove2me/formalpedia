-- Prove2me | solution 1 for GlobalTheory.T.isDomain_monicRoots_of_isIndEtale_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:29:45.368159+00:00
-- url     : https://prove2.me/submissions/44f4e87f-362f-4187-ab5f-0a54c250dcd2

import Mathlib
import Definitions.hex_4a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDomainMonicRootsOfIsIndEtaleLocal
import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_9f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDomainMonicRootsOfIsIndEtaleLocalStatement
import Theorems.hex_5b.hex_b0.Thm_GlobalTheory_LocalIndEtAIC_isDomain_aic_of_indEt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T O : Type) [CommRing T] [CommRing O] [IsLocalRing O] [Algebra T O], IndEt T O → (∀ (E : Type) [CommRing E] [Algebra T E] [Algebra.Etale T E] (P : Ideal E) [P.IsPrime], IsDomain (Localization.AtPrime P) ∧ AIC (Localization.AtPrime P)) → IsDomain O ∧ AIC O := by
  first | (exact @GlobalTheory.LocalIndEtAIC.isDomain_aic_of_indEt) | (exact GlobalTheory.LocalIndEtAIC.isDomain_aic_of_indEt) | (intros; apply GlobalTheory.LocalIndEtAIC.isDomain_aic_of_indEt  <;> assumption)
end _root_.GlobalTheory.T
