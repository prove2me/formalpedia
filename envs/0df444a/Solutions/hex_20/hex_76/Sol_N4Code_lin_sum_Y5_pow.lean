-- Prove2me | solution 1 for N4Code.lin_sum_Y5_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:41:32.896385+00:00
-- url     : https://prove2.me/submissions/0d10420d-a974-48a3-9534-d36c9f5634ae

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_b4.hex_9c.Thm_N4Code_linAlpha5_n_zero
import Theorems.hex_47.hex_c5.Thm_N4Code_sum_by_dist


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u) (r : ℝ) :
    (∑ y ∈ Finset.univ.filter (linY5 C t), r ^ (dCode C y)) =
      ∑ d ∈ Finset.Icc 1 n, (linAlpha5 C t (d - 1) : ℝ) * r ^ (d - 1) := by
  have h0 : (linAlpha5 C t n : ℝ) = 0 := by
    simp [linAlpha5_n_zero C C' t hcol hcol' hsame]
  calc
    (∑ y ∈ Finset.univ.filter (linY5 C t), r ^ (dCode C y))
        = ∑ d ∈ Finset.Icc 0 n, (linAlpha5 C t d : ℝ) * r ^ d := by
          rw [sum_by_dist C (linY5 C t) (fun d => r ^ d)]
          simp [linAlpha5]
    _ = ∑ e ∈ Finset.Icc 1 (n + 1), (linAlpha5 C t (e - 1) : ℝ) * r ^ (e - 1) := by
          refine Finset.sum_bij (fun d _ => d + 1) ?_ ?_ ?_ ?_
          · intro d hd
            simp [Finset.mem_Icc] at hd ⊢
            omega
          · intro a ha b hb hab
            omega
          · intro e he
            refine ⟨e - 1, ?_, ?_⟩
            · simp [Finset.mem_Icc] at he ⊢
              omega
            · have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
              omega
          · intro d hd
            have hsub : (d + 1) - 1 = d := by omega
            rw [hsub]
    _ = ∑ e ∈ Finset.Icc 1 n, (linAlpha5 C t (e - 1) : ℝ) * r ^ (e - 1) := by
          have htop : ∑ e ∈ Finset.Icc (n + 1) (n + 1),
              (linAlpha5 C t (e - 1) : ℝ) * r ^ (e - 1) = 0 := by
            simp [h0]
          have hsplit : Finset.Icc 1 (n + 1) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (n + 1) := by
            ext e
            simp [Finset.mem_Icc]
            omega
          rw [hsplit, Finset.sum_union]
          · rw [htop]
            simp
          · simp [Finset.disjoint_left]
            omega
end N4Code
