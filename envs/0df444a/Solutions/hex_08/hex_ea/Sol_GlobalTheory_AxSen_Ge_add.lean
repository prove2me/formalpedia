-- Prove2me | solution 1 for GlobalTheory.AxSen.Ge.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:51:59.495208+00:00
-- url     : https://prove2.me/submissions/60a86bb3-5ae5-41ac-8dc4-f820da491941

import Mathlib
import Definitions.hex_c6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeNatCastIff
import Theorems.hex_42.hex_22.Thm_GlobalTheory_AxSen_Ge_of_le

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
theorem _root_.solution {w w' : K} {q : ℚ}
    (h : _root_.GlobalTheory.AxSen.Ge A ϖ w q) (h' : _root_.GlobalTheory.AxSen.Ge A ϖ w' q) :
    _root_.GlobalTheory.AxSen.Ge A ϖ (w + w') q := by
  rcases le_total (A.valuation w) (A.valuation w') with hle | hle
  · exact h'.of_le ((Valuation.map_add _ _ _).trans (max_le hle le_rfl))
  · exact h.of_le ((Valuation.map_add _ _ _).trans (max_le le_rfl hle))
end _root_.GlobalTheory.AxSen.Ge
end GlobalTheory.AxSen
