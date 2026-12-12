-- Prove2me | solution 2 for SandpileSharpHessianExt.sumFin_ge_elem
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:20:55.040909+00:00
-- url     : https://prove2.me/submissions/60ac3816-bd53-4bbf-82e4-586cde62d303

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_b2.hex_06.Thm_SandpileSharpHessianExt_sumFin_nonneg

open SandpileSharpHessianExt

theorem solution {n : Nat} {f : Fin n → Int} (hf : ∀ k, 0 ≤ f k) (i : Fin n) :
    f i ≤ sumFin n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [sumFin]
    have hrest : 0 ≤ sumFin m (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) :=
      sumFin_nonneg (fun k => hf ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    have hlast : 0 ≤ f ⟨m, Nat.lt_succ_self m⟩ := hf ⟨m, Nat.lt_succ_self m⟩
    by_cases hlt : i.val < m
    · have hi : f ⟨i.val, Nat.lt_succ_of_lt hlt⟩ ≤ sumFin m (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) :=
        ih (fun k => hf ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) ⟨i.val, hlt⟩
      have hfin : (⟨i.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = i := Fin.ext rfl
      rw [hfin] at hi
      omega
    · have hisLt := i.isLt
      have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change i.val = m; omega)
      rw [heq]
      omega
