-- Prove2me | solution 1 for SumsDifferences.NonShannon.HS_comp_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:30.968279+00:00
-- url     : https://prove2.me/submissions/96993cb8-ead5-445c-b2b3-abca377c8cb6

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {n : ℕ} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (v : Fin n → ι → G) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    HS s p (fun j => v (σ j)) S = HS s p v (S.map σ.toEmbedding) := by
  classical
  refine pushEntropy_eq_of_comp hp (fun f => fun j => f (σ.symm j)) (fun g => fun j => g (σ j)) ?_ ?_
  · intro i _
    funext j
    simp only [Finset.mem_map_equiv, Equiv.apply_symm_apply]
  · intro i _
    funext j
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
end SumsDifferences.NonShannon
