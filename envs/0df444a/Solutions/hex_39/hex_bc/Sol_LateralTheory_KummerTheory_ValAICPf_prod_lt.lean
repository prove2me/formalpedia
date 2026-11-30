-- Prove2me | solution 1 for LateralTheory.KummerTheory.ValAICPf.prod_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:29:06.050409+00:00
-- url     : https://prove2.me/submissions/825ce5e5-b1dd-46ca-b972-e4bda15dd950

import Definitions.hex_8a.hex_73.Def_Development_EtaleCohomology_KummerTheory_PlacePf
import Definitions.hex_95.hex_cf.Def_Development_EtaleCohomology_KummerTheory_PlacePfVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ValAICPf
variable {K : Type} [Field K] [IsAlgClosed K] (T : ValuationSubring K)
namespace LateralTheory.KummerTheory.ValAICPf
theorem _root_.solution (s : Multiset K) (hs : ∀ r ∈ s, T.valuation r ≤ 1) (h : T.valuation s.prod < 1) :
    ∃ r ∈ s, T.valuation r < 1 := by
  by_contra hc
  push_neg at hc
  have : T.valuation s.prod = 1 := by
    rw [map_multiset_prod]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    exact le_antisymm (hs r hr) (hc r hr)
  rw [this] at h; exact lt_irrefl _ h
end LateralTheory.KummerTheory.ValAICPf
