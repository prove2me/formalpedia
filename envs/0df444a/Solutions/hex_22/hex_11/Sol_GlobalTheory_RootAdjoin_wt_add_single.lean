-- Prove2me | solution 1 for GlobalTheory.RootAdjoin.wt_add_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:00.147038+00:00
-- url     : https://prove2.me/submissions/14f0a05d-4dee-42b4-a4d7-52cce7a30377

import Mathlib
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularAdjoinRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open MvPolynomial
open GlobalTheory GlobalTheory.RootAdjoin
variable {R : Type} [CommRing R] {r : ℕ} (n : ℕ) (x : Fin r → R)
namespace GlobalTheory.RootAdjoin
theorem _root_.solution (hn : 0 < n) (b : Fin r →₀ ℕ) (i : Fin r) :
    wt n x (b + Finsupp.single i n) = x i * wt n x b := by
  classical
  unfold wt
  by_cases h : ∀ j, n ∣ b j
  · have h' : ∀ j, n ∣ (b + Finsupp.single i n) j := by
      intro j
      rw [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs
      · exact (Nat.dvd_add_self_right).mpr (h j)
      · simpa using h j
    rw [if_pos h', if_pos h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => x j ^ (b j / n)) (Finset.mem_univ i)]
    have h1 : (b + Finsupp.single i n) i / n = b i / n + 1 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_div_right _ hn]
    have h2 : ∏ j ∈ Finset.univ.erase i, x j ^ ((b + Finsupp.single i n) j / n) =
        ∏ j ∈ Finset.univ.erase i, x j ^ (b j / n) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Finset.ne_of_mem_erase hj).symm, add_zero]
    rw [h1, h2, pow_succ]
    ring
  · have h' : ¬ ∀ j, n ∣ (b + Finsupp.single i n) j := by
      push_neg at h ⊢
      obtain ⟨j, hj⟩ := h
      refine ⟨j, ?_⟩
      rw [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with hij
      · subst hij; rwa [Nat.dvd_add_self_right]
      · rwa [add_zero]
    rw [if_neg h', if_neg h, mul_zero]
end GlobalTheory.RootAdjoin
