-- Prove2me | solution 1 for LateralTheory.DivDb.GenSpecProof.GenSpec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:59:55.782532+00:00
-- url     : https://prove2.me/submissions/584d619c-2db5-48df-9cc0-d9fed5d9f117

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ab.hex_d1.Def_Development_EtaleCohomology_DivisorCycles_GenSpecProof
import Theorems.hex_8d.hex_32.Thm_LateralTheory_DivDb_GenSpecProof_eig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GenSpecProof
open LateralTheory.DivDb Finset
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.GenSpecProof
theorem _root_.solution : GenSpec := by
  intro C _ N n p x π hp hxu hx
  classical
  refine ⟨⋃ a : Fin (n + 1), ⋃ b : Fin (n + 1), Set.image2 (fun β β' => β' ^ (a : ℕ) / β ^ (b : ℕ))
    (↑(x ^ (a : ℕ)).charpoly.roots.toFinset) (↑(x ^ (b : ℕ)).charpoly.roots.toFinset), ?_, ?_⟩
  · exact Set.finite_iUnion fun a => Set.finite_iUnion fun b =>
      (Finset.finite_toSet _).image2 _ (Finset.finite_toSet _)
  intro τ hτ hml i j hij l v w hv hw hyv hyw hsv hsw
  obtain ⟨β, hβ0, hβr, hβ⟩ := eig hp hxu hx τ hτ i l v hv hyv hsv
  obtain ⟨β', hβ0', hβr', hβ'⟩ := eig hp hxu hx τ hτ j l w hw hyw hsw
  have hO : (univ.filter (fun m => π.SameCycle i m)).Nonempty := ⟨i, mem_filter.2 ⟨mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩⟩
  have hO' : (univ.filter (fun m => π.SameCycle j m)).Nonempty := ⟨j, mem_filter.2 ⟨mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩⟩
  have hd : Disjoint (univ.filter (fun m => π.SameCycle i m)) (univ.filter (fun m => π.SameCycle j m)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hij (h1.trans h2.symm)
  have hc : ∀ O : Finset (Fin n), O.card < n + 1 := fun O =>
    Nat.lt_succ_of_le ((card_le_univ O).trans (by simp))
  refine hml _ _ hO hO' hd (β' ^ (univ.filter (fun m => π.SameCycle i m)).card /
    β ^ (univ.filter (fun m => π.SameCycle j m)).card) ?_ ?_
  · refine Set.mem_iUnion.2 ⟨⟨_, hc (univ.filter (fun m => π.SameCycle i m))⟩, Set.mem_iUnion.2
      ⟨⟨_, hc (univ.filter (fun m => π.SameCycle j m))⟩, Set.mem_image2_of_mem ?_ ?_⟩⟩
    · simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).2 hβr
    · simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).2 hβr'
  · rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hβ0), ← mul_pow, ← hβ, ← pow_mul,
      ← mul_pow, mul_comm β', ← hβ', ← pow_mul, mul_comm]
end LateralTheory.DivDb.GenSpecProof
