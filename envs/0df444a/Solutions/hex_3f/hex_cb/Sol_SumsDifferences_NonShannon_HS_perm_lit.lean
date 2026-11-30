-- Prove2me | solution 1 for SumsDifferences.NonShannon.HS_perm_lit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:20.466491+00:00
-- url     : https://prove2.me/submissions/4e6ae29f-3056-41e1-b1ea-0016a8a226bb

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Theorems.hex_0d.hex_79.Thm_SumsDifferences_NonShannon_HS_comp_perm

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {n : ℕ} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (v : Fin n → ι → G) (σ : Equiv.Perm (Fin n)) {S S' : Finset (Fin n)}
    (h : S.map σ.toEmbedding = S') : HS s p (fun j => v (σ j)) S = HS s p v S' := by
  rw [HS_comp_perm hp, h]
end SumsDifferences.NonShannon
