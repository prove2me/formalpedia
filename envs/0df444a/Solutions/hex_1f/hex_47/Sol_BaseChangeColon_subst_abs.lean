-- Prove2me | solution 1 for BaseChangeColon.subst_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:05:05.15097+00:00
-- url     : https://prove2.me/submissions/35f979ea-3d67-4afd-8065-5d95c6eeaed5

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
import Theorems.hex_f6.hex_34.Thm_BaseChangeColon_evL_C_mul
import Theorems.hex_34.hex_01.Thm_BaseChangeColon_prod_map_toMultiset
import Theorems.hex_b2.hex_68.Thm_BaseChangeColon_subst_multiset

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
theorem _root_.solution [AddCommGroup G] [Fintype σ] (d : ℕ) (n : List G → ℝ)
    (hp : ∀ l l', l.Perm l' → n l = n l')
    (ha : ∀ b b' l, l.length + 1 = d → n ((b + b') :: l) = n (b :: l) + n (b' :: l))
    (cls : σ → G) (M : σ' → σ → ℤ) (H : MvPolynomial σ' ℝ) (m : ℕ) (hH : H.IsHomogeneous m)
    (Q : List G) (hQ : m + Q.length = d) :
    (∑ μ ∈ H.support, H.coeff μ * n ((μ.toMultiset.map fun t => ∑ i, M t i • cls i).toList ++ Q)) =
      evL (fun μ => n ((μ.toMultiset.map cls).toList ++ Q))
        (aeval (fun t => ∑ i, (C (M t i : ℝ) * X i : MvPolynomial σ ℝ)) H) := by
  conv_rhs => rw [H.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun μ hμ => ?_)
  have hdeg : Multiset.card μ.toMultiset = m := by
    have h := hH (mem_support_iff.mp hμ)
    rw [← h]
    simp [Finsupp.card_toMultiset, Finsupp.weight_apply, Finsupp.sum]
  rw [aeval_monomial, algebraMap_eq, evL_C_mul, ← prod_map_toMultiset,
    ← subst_multiset d n hp ha cls M μ.toMultiset Q (by rw [hdeg]; exact hQ)]
end BaseChangeColon
