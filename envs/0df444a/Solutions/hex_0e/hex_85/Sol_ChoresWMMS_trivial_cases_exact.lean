-- Prove2me | solution 1 for ChoresWMMS.trivial_cases_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:47:45.1295+00:00
-- url     : https://prove2.me/submissions/fea3483e-81e9-41af-bb03-398bcbb549ce

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) :
    (IsEmpty M → ∀ A : M → N, IsApproxWMMS I 1 A) ∧
    (Subsingleton N → ∀ A : M → N, IsApproxWMMS I 1 A) := by
  constructor
  · intro hM A i
    have h0 : ∀ (j : N) (B : M → N), I.cost j (bundle B i) = 0 := by
      intro j B
      unfold Instance.cost
      rw [Finset.eq_empty_of_isEmpty (bundle B i), Finset.sum_empty]
    rw [h0, one_mul]
    unfold WMMS
    apply mul_nonneg (hI.1 i).le
    apply Finset.le_inf'
    intro B _
    unfold unfairness
    apply le_trans _ (Finset.le_sup' _ (mem_univ i))
    apply div_nonneg _ (hI.1 i).le
    unfold Instance.cost
    exact Finset.sum_nonneg (fun e _ => hI.2 i e)
  · intro hN A i
    have hb : ∀ (B : M → N) (j : N), bundle B j = univ := by
      intro B j
      unfold bundle
      ext e; simp [Subsingleton.elim (B e) j]
    have hun : ∀ B : M → N, unfairness I i B = I.cost i univ / I.w i := by
      intro B
      unfold unfairness
      apply le_antisymm
      · apply Finset.sup'_le
        intro j _
        rw [hb B j, Subsingleton.elim j i]
      · apply le_trans _ (Finset.le_sup' _ (mem_univ i))
        rw [hb B i]
    have hW : WMMS I i = I.cost i univ := by
      unfold WMMS
      have : (univ : Finset (M → N)).inf' univ_nonempty (fun B => unfairness I i B) =
          I.cost i univ / I.w i := by
        apply le_antisymm
        · obtain ⟨B⟩ : Nonempty (M → N) := inferInstance
          exact le_trans (Finset.inf'_le _ (mem_univ B)) (le_of_eq (hun B))
        · apply Finset.le_inf'
          intro B _
          rw [hun B]
      rw [this]
      field_simp [(hI.1 i).ne']
    rw [hW, one_mul, hb A i]
