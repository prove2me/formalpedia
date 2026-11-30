-- Prove2me | solution 1 for CountingLinExt33.Main.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T07:01:58.035626+00:00
-- url     : https://prove2.me/submissions/49c009b1-e3c8-49f5-b614-37d8977ae1ff

import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders

open CountingLinExt33.Main

private theorem sum_rank {m t : ℕ} (g : Fin t → Fin m) (rank : Fin m ≃ Fin m) :
    (∑ i : Fin t, (rank (g i)).val) =
      ∑ y : Fin m, multiplicity g y * (rank y).val := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ)
    (g := g) (fun _ _ => Finset.mem_univ _) (fun y => (rank y).val)]
  simp [CountingLinExt33.Main.multiplicity, Finset.sum_const]

theorem solution (m t : ℕ) (S : Fin t → Finset (Fin m))
    (_hS : ∀ i, (S i).Nonempty) (g g' : Fin t → Fin m)
    (hg : Realizable S g) (hg' : Realizable S g')
    (hm : ∀ y, multiplicity g y = multiplicity g' y) : g = g' := by
  classical
  obtain ⟨rank, hmin⟩ := hg
  obtain ⟨_, hchoice⟩ := hg'
  have hle (i : Fin t) : (rank (g i)).val ≤ (rank (g' i)).val :=
    (hmin i).2 _ (hchoice i).1
  have heq : (∑ i : Fin t, (rank (g i)).val) = ∑ i : Fin t, (rank (g' i)).val := by
    rw [sum_rank, sum_rank]
    simp_rw [hm]
  funext i
  apply rank.injective
  apply Fin.ext
  apply Nat.le_antisymm (hle i)
  by_contra! hi
  exact (ne_of_lt (Finset.sum_lt_sum (fun j _ => hle j)
    ⟨i, Finset.mem_univ i, hi⟩)) heq
