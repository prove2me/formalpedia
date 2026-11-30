-- Prove2me | solution 1 for GlobalTheory.T.derivationOn_adjoin_mem_span_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:22:30.262045+00:00
-- url     : https://prove2.me/submissions/cf7c994e-705f-4fba-aaa4-d2091895af60

import Mathlib
import Definitions.hex_0d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnAdjoinMemSpanImage
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_1f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnAdjoinMemSpanImageStatement
import Theorems.hex_93.hex_4d.Thm_GlobalTheory_AlmostEt_derOn_adjoin_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A S M : Type) [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M] (s : Set S) (D : S → M), IsDerOn (Algebra.adjoin A s) D → ∀ x ∈ Algebra.adjoin A s, D x ∈ Submodule.span S (D '' s) := by
  first | exact @GlobalTheory.AlmostEt.derOn_adjoin_mem_span | exact GlobalTheory.AlmostEt.derOn_adjoin_mem_span | (intros; apply GlobalTheory.AlmostEt.derOn_adjoin_mem_span <;> assumption)
end _root_.GlobalTheory.T
