-- Prove2me | solution 1 for GlobalTheory.AxSen.Ge.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:56:28.911694+00:00
-- url     : https://prove2.me/submissions/8f534a23-36e6-461c-9157-ac9d3caee3f6

import Mathlib
import Definitions.hex_c6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeNatCastIff
import Theorems.hex_08.hex_ea.Thm_GlobalTheory_AxSen_Ge_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AxSen
variable {K : Type} [Field K]
variable {A : ValuationSubring K} {ϖ : K}
variable {K : Type} [Field K]
variable {A : ValuationSubring K} {ϖ : K}
namespace GlobalTheory.AxSen
namespace _root_.GlobalTheory.AxSen.Ge
theorem _root_.solution {x y z : K} {q : ℚ}
    (h : _root_.GlobalTheory.AxSen.Ge A ϖ (x - y) q) (h' : _root_.GlobalTheory.AxSen.Ge A ϖ (y - z) q) :
    _root_.GlobalTheory.AxSen.Ge A ϖ (x - z) q := by
  have := h.add h'
  rwa [sub_add_sub_cancel] at this
end _root_.GlobalTheory.AxSen.Ge
end GlobalTheory.AxSen
