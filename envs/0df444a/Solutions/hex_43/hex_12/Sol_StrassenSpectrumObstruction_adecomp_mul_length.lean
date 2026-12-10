-- Prove2me | solution 1 for StrassenSpectrumObstruction.adecomp_mul_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:42:33.149513+00:00
-- url     : https://prove2.me/submissions/5d85c9f9-78e4-43ce-adb3-ba9f489560af

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP
import Theorems.hex_f3.hex_35.Thm_StrassenSpectrumObstruction_listProd_length
import Theorems.hex_22.hex_2e.Thm_StrassenSpectrumObstruction_listSum_listProd

open StrassenSpectrumObstruction

theorem solution {S : Type} (R : StrassenSemiring S) (A : S → Prop)
    (hA_mul : ∀ a b, A a → A b → A (R.mul a b))
    {s t : S} (ds : ADecomp R A s) (dt : ADecomp R A t) :
    ∃ dst : ADecomp R A (R.mul s t), dst.elems.length = ds.elems.length * dt.elems.length := by
  have hmem_prod : ∀ (xs ys : List S) (z : S),
      z ∈ listProd R xs ys → ∃ x y, x ∈ xs ∧ y ∈ ys ∧ z = R.mul x y := by
    intro xs
    induction xs with
    | nil => intro ys z hz; simp [listProd] at hz
    | cons x xs ih =>
        intro ys z hz
        simp only [listProd, List.mem_append, List.mem_map] at hz
        rcases hz with ⟨y, hy, rfl⟩ | hrest
        · exact ⟨x, y, List.Mem.head _, hy, rfl⟩
        · obtain ⟨x', y', hx', hy', rfl⟩ := ih ys z hrest
          exact ⟨x', y', List.Mem.tail _ hx', hy', rfl⟩
  refine ⟨{
    elems := listProd R ds.elems dt.elems
    mem_A := fun z hz => by
      obtain ⟨x, y, hx, hy, rfl⟩ := hmem_prod ds.elems dt.elems z hz
      exact hA_mul x y (ds.mem_A x hx) (dt.mem_A y hy)
    each_le := fun z hz => by
      obtain ⟨x, y, hx, hy, rfl⟩ := hmem_prod ds.elems dt.elems z hz
      exact R.mul_le_mul x s y t (ds.each_le x hx) (dt.each_le y hy)
    sum_ge := by
      rw [listSum_listProd]
      exact R.mul_le_mul _ _ _ _ ds.sum_ge dt.sum_ge
  }, listProd_length R ds.elems dt.elems⟩
