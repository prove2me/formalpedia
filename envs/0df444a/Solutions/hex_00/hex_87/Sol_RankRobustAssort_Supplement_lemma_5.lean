-- Prove2me | solution 1 for RankRobustAssort.Supplement.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:30:20.446875+00:00
-- url     : https://prove2.me/submissions/297badd1-5a44-450f-bb88-6a6d54a1f923

import Mathlib
import Definitions.hex_59.hex_4e.Def_RankRobustAssort_SHat
import Definitions.hex_5f.hex_88.Def_RankRobustAssort_Supplement_revPast

open RankRobustAssort
open RankRobustAssort.Supplement

/-- **Lemma 5.** If `ℳ = S̃`, then `Ŝ = {S ⊆ 𝒩₀ : {0,n} ⊆ S}`.

Sturt, arXiv:2112.05010v4, Lemma 5, p.14.

Formalization Note: `ℳ = S̃` is `P.S = revPast n` (so `M = n`); the revenues, data, radius and
norm of `P` are arbitrary, since `Ŝ` depends only on the revenues and the past assortments. The
product `n` is `Fin.last n`. -/
theorem solution {n : ℕ} (P : Problem n n) (hS : P.S = revPast n) :
    SHat P = {S | 0 ∈ S ∧ Fin.last n ∈ S} := by
      ext S
      simp only [SHat, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h0, h⟩
        refine ⟨h0, ?_⟩
        by_cases hn : (0 : Fin (n+1)) = Fin.last n
        · rw [hn] at h0; exact h0
        · apply h 0 h0 (Fin.last n) (P.r_strictMono (lt_of_le_of_ne (Fin.zero_le _) hn))
          intro k _
          simp [Mset, hS, revPast]
      · rintro ⟨h0, hn⟩
        refine ⟨h0, fun i' hi' i hr hM => ?_⟩
        have hlt : i' < i := P.r_strictMono.lt_iff_lt.mp hr
        by_cases hi : i = Fin.last n
        · rw [hi]; exact hn
        · exfalso
          have hi2 : i.val < n := by
            have := i.isLt
            have : i.val ≠ n := fun h => hi (Fin.ext (by simp [h]))
            omega
          have hlt' : i'.val < i.val := hlt
          have hin : i'.val < n := by omega
          have hk : (⟨i'.val, hin⟩ : Fin n) ∈ Mset P i' := by simp [Mset, hS, revPast]
          have := hM hk
          simp [Mset, hS, revPast] at this
          rcases this with h | h
          · omega
          · exact hi h
