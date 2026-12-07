-- Prove2me | solution 1 for RankRobustAssort.Supplement.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:30:28.074337+00:00
-- url     : https://prove2.me/submissions/44ffb643-8bb7-4101-9180-1e21ad5aa6b6

import Mathlib
import Definitions.hex_8b.hex_d5.Def_RankRobustAssort_InL
import Definitions.hex_6f.hex_99.Def_RankRobustAssort_Supplement_Bset

open RankRobustAssort
open RankRobustAssort.Supplement

/-- **Lemma 10.** If Assumption 1 holds (the past assortments are nested, `S₁ ⊂ ⋯ ⊂ S_M`; stated with `⊆`), then
`ℒ = {(i₁,…,i_M) ∈ S₁ × ⋯ × S_M : for each m ∈ {1,…,M−1}, i_{m+1} ∈ {i_m} ∪ B_{m+1}}`.

Sturt, arXiv:2112.05010v4, Assumption 1 and Lemma 10, p.19; `B_m`, (3), p.19.

Formalization Note: Assumption 1 is `hnest`: inclusion `P.S m ⊆ P.S m'` for all Lean
indices `m < m'`. The printed chain `S₁ ⊂ ⋯ ⊂ S_M` (strict, while the surrounding prose says "each
assortment is a subset of the subsequent assortment") implies it, so the statement covers both
readings; the lemma also holds when consecutive past assortments coincide (then `B_{m+1} = ∅`). Tuples are
`t : Fin M → Fin (n+1)`, Lean index `k` = paper index `k + 1`, so "`m ∈ {1,…,M−1}`, `i_{m+1}`" is
"`k` with `k + 1 < M`, `t (k+1)`". The §5 standing assumption `⋃_m S_m = 𝒩₀` (Remark 3, p.16) is
not assumed. The set equality is stated pointwise for every tuple. -/
theorem solution {n M : ℕ} (P : Problem n M)
    (hnest : ∀ m m' : Fin M, m < m' → P.S m ⊆ P.S m') (t : Fin M → Fin (n + 1)) :
    InL P t ↔
      (∀ m, t m ∈ P.S m) ∧
      ∀ (k : ℕ) (hk : k + 1 < M),
        t ⟨k + 1, hk⟩ = t ⟨k, Nat.lt_of_succ_lt hk⟩ ∨ t ⟨k + 1, hk⟩ ∈ Bset P ⟨k + 1, hk⟩ := by
          constructor
          · rintro ⟨σ, h⟩
            refine ⟨fun m => (h m).1, fun k hk => ?_⟩
            by_cases hB : t ⟨k + 1, hk⟩ ∈ Bset P ⟨k + 1, hk⟩
            · exact Or.inr hB
            · left
              unfold Bset at hB
              rw [Finset.mem_sdiff] at hB
              push Not at hB
              obtain ⟨m', hm', hmem⟩ := Finset.mem_biUnion.mp (hB (h _).1)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm'
              have hk' : t ⟨k + 1, hk⟩ ∈ P.S ⟨k, Nat.lt_of_succ_lt hk⟩ := by
                by_cases he : m' = ⟨k, Nat.lt_of_succ_lt hk⟩
                · rw [← he]; exact hmem
                · apply hnest m' _ _ hmem
                  have : m'.val < k + 1 := hm'
                  have : m'.val ≠ k := fun h' => he (Fin.ext h')
                  show m'.val < k
                  omega
              have h1 := (h ⟨k, Nat.lt_of_succ_lt hk⟩).2 _ hk'
              have h2 := (h ⟨k + 1, hk⟩).2 _
                (hnest ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (by show k < k + 1; omega)
                  (h ⟨k, Nat.lt_of_succ_lt hk⟩).1)
              exact σ.injective (le_antisymm h2 h1)
          · rintro ⟨hS, hC⟩
            have key : ∀ m : Fin M, ∀ d : ℕ, ∀ hd : m.val + d < M,
                t ⟨m.val + d, hd⟩ ∈ P.S m → t ⟨m.val + d, hd⟩ = t m := by
              intro m d
              induction d with
              | zero => intro hd _; rfl
              | succ d ih =>
                intro hd hmem
                rcases hC (m.val + d) hd with h | h
                · have hd' : m.val + d < M := by omega
                  have := ih hd'
                  rw [show (⟨m.val + (d + 1), hd⟩ : Fin M) = ⟨m.val + d + 1, hd⟩ from rfl, h] at hmem ⊢
                  exact this hmem
                · exfalso
                  unfold Bset at h
                  rw [Finset.mem_sdiff] at h
                  apply h.2
                  rw [Finset.mem_biUnion]
                  refine ⟨m, ?_, hmem⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  show m.val < m.val + d + 1
                  omega
            have key2 : ∀ m m' : Fin M, m ≤ m' → t m' ∈ P.S m → t m' = t m := by
              intro m m' hle hmem
              have hd : m.val + (m'.val - m.val) < M := by have := m'.isLt; have : m.val ≤ m'.val := hle; omega
              have e : m' = ⟨m.val + (m'.val - m.val), hd⟩ := by
                apply Fin.ext; have : m.val ≤ m'.val := hle; simp; omega
              rw [e] at hmem ⊢
              exact key m _ hd hmem
            let g : Fin (n + 1) → ℕ := fun i =>
              ((Finset.univ.filter (fun m : Fin M => t m = i)).sup (fun m => m.val + 1))
            let f : Fin (n + 1) → ℕ := fun i => M - g i
            have hgt : ∀ m : Fin M, m.val + 1 ≤ g (t m) := by
              intro m
              exact Finset.le_sup (f := fun m : Fin M => m.val + 1)
                (by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
            have hgj : ∀ m : Fin M, ∀ j ∈ P.S m, j ≠ t m → g j ≤ m.val := by
              intro m j hj hne
              apply Finset.sup_le
              intro m' hm'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm'
              by_contra hcon
              have : m ≤ m' := by show m.val ≤ m'.val; omega
              exact hne (hm' ▸ key2 m m' this (hm' ▸ hj))
            have hflt : ∀ m : Fin M, ∀ j ∈ P.S m, j ≠ t m → f (t m) < f j := by
              intro m j hj hne
              have h1 := hgt m
              have h2 := hgj m j hj hne
              have h3 := m.isLt
              show M - g (t m) < M - g j
              omega
            let τ := Tuple.sort f
            have hmono := Tuple.monotone_sort f
            refine ⟨τ⁻¹, fun m => ⟨hS m, fun j hj => ?_⟩⟩
            by_cases hne : j = t m
            · rw [hne]
            · have hlt := hflt m j hj hne
              by_contra hcon
              push Not at hcon
              have := hmono hcon.le
              simp only [Function.comp, τ, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
              omega
