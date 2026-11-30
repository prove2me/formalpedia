-- Prove2me | solution 1 for BaseChangeColon.prod_map_toMultiset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:40:46.352432+00:00
-- url     : https://prove2.me/submissions/4c926fef-d48e-4626-82ba-56fcd6d7493b

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}
namespace BaseChangeColon
theorem _root_.solution {A : Type} [CommMonoid A] (f : σ → A) (μ : σ →₀ ℕ) :
    (μ.toMultiset.map f).prod = μ.prod fun a k => f a ^ k := by
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
end BaseChangeColon
