-- Prove2me | solution 1 for Farhat2026.mms_of_partition
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:13:23.605488+00:00
-- url     : https://prove2.me/submissions/27c8429a-6a12-4605-8ddf-cd1bb68433e5

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib
namespace Farhat2026

open Finset

theorem _root_.solution {M : Type*} [Fintype M] [DecidableEq M] (v : M → ℚ) (n : ℕ) (hn : 0 < n)
    (f : M → Fin n) (hf : ∀ j, bundleValue v (partBundle f j) = 1) : IsMMS v n 1 := by
  have key : ∀ f' : M → Fin n, ∑ j, bundleValue v (partBundle f' j) = ∑ g, v g := by
    intro f'
    simp only [bundleValue, partBundle]
    exact Finset.sum_fiberwise _ _ _
  refine ⟨⟨f, fun j => (hf j).ge⟩, fun f' => ?_⟩
  by_contra hc
  push_neg at hc
  have h1 := key f
  have h2 := key f'
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  have : ∑ j : Fin n, (1:ℚ) < ∑ j, bundleValue v (partBundle f' j) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun j _ => hc j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  linarith

end Farhat2026

