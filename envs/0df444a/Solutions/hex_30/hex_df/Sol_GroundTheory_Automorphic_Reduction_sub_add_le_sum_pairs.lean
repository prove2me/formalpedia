-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.sub_add_le_sum_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:54:49.693451+00:00
-- url     : https://prove2.me/submissions/dcbbe2ea-420d-4afe-a7f6-9f92ed526a0f

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Theorems.hex_1c.hex_5d.Thm_GroundTheory_Automorphic_Reduction_pair_sub_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Finset Real
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction
variable {m : ℕ} {x : Fin (m + 1) → ℝ} {L : ℝ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution (hx : ∀ l : Fin m, L ≤ x l.castSucc - x l.succ) (l : Fin m) :
    x l.castSucc - x l.succ +
        (Fintype.card (StrictUpperIndex (Fin (m + 1))) : ℝ) * (((m : ℝ) + 1) * min L 0) ≤
      ∑ p : StrictUpperIndex (Fin (m + 1)), (x p.1.1 - x p.1.2) := by
  classical
  set c : ℝ := ((m : ℝ) + 1) * min L 0 with hc
  have hc0 : c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_right _ _)
  set p₀ : StrictUpperIndex (Fin (m + 1)) := ⟨(l.castSucc, l.succ), Fin.castSucc_lt_succ⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
  refine add_le_add le_rfl ?_
  calc (Fintype.card (StrictUpperIndex (Fin (m + 1))) : ℝ) * c
      ≤ ((Finset.univ.erase p₀).card : ℝ) * c := by
        refine mul_le_mul_of_nonpos_right ?_ hc0
        exact_mod_cast (Finset.card_erase_le).trans (le_of_eq Finset.card_univ)
    _ = ∑ _p ∈ Finset.univ.erase p₀, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ Finset.univ.erase p₀, (x p.1.1 - x p.1.2) :=
        Finset.sum_le_sum fun p _ => pair_sub_ge hx p.2
end GroundTheory.Automorphic.Reduction
