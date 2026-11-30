-- Prove2me | Definitions.hex_cc.hex_97.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_K
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_K
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:24:10.588536+00:00
-- url     : https://prove2.me/theorems/cc971b6c-9a7c-46d3-94b0-dc1e7fdbb8e1
-- title:
--   ENUM library K: parsing the attempt input into the parameter frame
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. Phase 1 of the attempt program: the input words $n,\tau,z_1,\dots,z_n,w,\alpha,\beta$ are read and stored in a parameter frame, with $n$ padded to $n'=\mathrm{padLen}(n)$.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_5e.hex_9c.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_J
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

theorem attWords_eq {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) :
    attWords z τ w α β = (n : ℤ) :: τ :: (List.ofFn z ++ [(w : ℤ), (α : ℤ), (β : ℤ)]) := by
  simp [attWords, instanceWords]

theorem attWords_length {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) :
    (attWords z τ w α β).length = n + 5 := by
  rw [attWords_eq]; simp

section INP
variable {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ)

theorem inp1 : initMem (attWords z τ w α β) 1 = n := by
  rw [attWords_eq]; rfl

theorem inp2 : initMem (attWords z τ w α β) 2 = τ := by
  rw [attWords_eq]; rfl

theorem inpz (i : ℕ) (hi : i < n) : initMem (attWords z τ w α β) (3 + i) = z ⟨i, hi⟩ := by
  rw [attWords_eq, show 3 + i = (i + 2) + 1 by ring]
  show ((n : ℤ) :: τ :: (List.ofFn z ++ [(w : ℤ), (α : ℤ), (β : ℤ)])).getD (i + 2) 0 = _
  rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_append _ _ _ _ (by simp [hi])]
  rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp

theorem inpz' (i : ℕ) : initMem (attWords z τ w α β) (3 + i) =
    if h : i < n then z ⟨i, h⟩ else if i = n then w else if i = n + 1 then α
      else if i = n + 2 then β else 0 := by
  split_ifs with h h1 h2 h3
  · exact inpz z τ w α β i h
  all_goals
    rw [attWords_eq, show 3 + i = (i + 2) + 1 by ring]
    show ((n : ℤ) :: τ :: (List.ofFn z ++ [(w : ℤ), (α : ℤ), (β : ℤ)])).getD (i + 2) 0 = _
    rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_ofFn]
  · subst h1; simp
  · subst h2; simp
  · subst h3; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem inp_abs_le (k : ℕ) (Mz : ℕ) (hz : ∀ i, |z i| ≤ Mz) (hτ : |τ| ≤ Mz) (hw : w ≤ Mz)
    (ha : α ≤ Mz) (hb : β ≤ Mz) (hn : n + 5 ≤ Mz) :
    |initMem (attWords z τ w α β) k| ≤ Mz := by
  rcases k with _ | k
  · show |((attWords z τ w α β).length : ℤ)| ≤ Mz
    rw [attWords_length, abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; push_cast; omega
  rcases k with _ | k
  · show |initMem (attWords z τ w α β) 1| ≤ Mz
    rw [inp1]; simp; omega
  rcases k with _ | k
  · show |initMem (attWords z τ w α β) 2| ≤ Mz
    rw [inp2]; exact hτ
  · rw [show k + 1 + 1 + 1 = 3 + k by ring, inpz']
    split_ifs
    · exact hz _
    all_goals simp; try omega

end INP

def o1 : List Op := [.set 99 19, .rd 21 12 12, .add 22 20 13, .rd 22 12 22, .add 23 20 14,
  .rd 23 12 23, .add 24 20 45, .rd 24 12 24, .add 25 20 45, .div 25 25 46, .mul 25 25 46,
  .div 26 25 13, .div 27 25 46, .add 28 20 11]

def st1 : List (ℕ × ℕ) := [(20, 6), (25, 5), (21, 10), (22, 7), (23, 8), (24, 9), (26, 18), (27, 39), (28, 40)]

def P1S : Stm := .seq (.ops o1) (.ops (stOps st1))

def RegK (y : St) : Prop := y 1 11 = 1 ∧ y 1 12 = 2 ∧ y 1 13 = 3 ∧ y 1 44 = 0

section MAIN1
variable {K Wb : ℕ} {low : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
theorem Sem_P1 {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β V : ℕ) (σ : St)
    (hK : Kregs (n + 5) σ) (h2 : ∀ i, σ 2 i = initMem (attWords z τ w α β) i) (h20 : σ 1 20 = n)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hKV : 20 < K) (hz : ∀ i, |z i| ≤ V) (hτ : |τ| ≤ V)
    (hw : w ≤ V) (hα : α ≤ V) (hβ : β ≤ V) (hnV : 6 * n + 50 ≤ V) :
    Sem K Wb low P1S σ (fun y => RegK y ∧ y 1 99 = 19 ∧ y 1 20 = n ∧
      y 19 6 = n ∧ y 19 5 = (padLen n : ℤ) ∧ y 19 10 = τ ∧ y 19 7 = w ∧ y 19 8 = α ∧ y 19 9 = β ∧
      y 19 18 = (padLen n / 3 : ℕ) ∧ y 19 39 = (padLen n / 6 : ℕ) ∧ y 19 40 = ((n + 1 : ℕ) : ℤ) ∧
      (∀ i, i ∉ [6, 5, 10, 7, 8, 9, 18, 39, 40] → y 19 i = σ 19 i) ∧
      (∀ t i, t ≠ 1 → t ≠ 19 → y t i = σ t i))
      ((14 : ℝ) * U K Wb + (18 : ℝ) * U K Wb) := by
  obtain ⟨k10, k11, k12, k13, k14, k45, k46, k43, k51, k15, k48, k49, k41, k44⟩ := hK
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  have hinpV : ∀ k, |initMem (attWords z τ w α β) k| ≤ V := fun k =>
    inp_abs_le z τ w α β k V hz hτ hw hα hβ (by omega)
  have e2 : σ 2 2 = τ := by rw [h2, inp2]
  have e3 : σ 2 (n + 3) = w := by rw [h2, show n + 3 = 3 + n by ring, inpz']; simp
  have e4 : σ 2 (n + 4) = α := by rw [h2, show n + 4 = 3 + (n + 1) by ring, inpz']; simp
  have e5 : σ 2 (n + 5) = β := by rw [h2, show n + 5 = 3 + (n + 2) by ring, inpz']; simp
  have hpad : (padLen n : ℤ) = (n + 5) / 6 * 6 := by unfold padLen; push_cast; ring
  set x1 := runOps low o1 σ with hx1
  have q1 : ((n : ℤ) + 3).toNat = n + 3 := by omega
  have q2 : ((n : ℤ) + 4).toNat = n + 4 := by omega
  have q3 : ((n : ℤ) + 5).toNat = n + 5 := by omega
  have r99 : x1 1 99 = 19 := by simp [hx1, o1, runOps, Op.sem, vupd_apply]
  have r20 : x1 1 20 = n := by simp [hx1, o1, runOps, Op.sem, vupd_apply, h20]
  have r21 : x1 1 21 = τ := by simp [hx1, o1, runOps, Op.sem, vupd_apply, k12, e2]
  have r22 : x1 1 22 = w := by simp [hx1, o1, runOps, Op.sem, vupd_apply, k12, k13, h20, q1, e3]
  have r23 : x1 1 23 = α := by simp [hx1, o1, runOps, Op.sem, vupd_apply, k12, k14, h20, q2, e4]
  have r24 : x1 1 24 = β := by simp [hx1, o1, runOps, Op.sem, vupd_apply, k12, k45, h20, q3, e5]
  have r25 : x1 1 25 = (padLen n : ℤ) := by
    simp [hx1, o1, runOps, Op.sem, vupd_apply, k45, k46, h20, hpad]
  have r26 : x1 1 26 = (padLen n / 3 : ℕ) := by
    simp [hx1, o1, runOps, Op.sem, vupd_apply, k45, k46, k13, h20]; unfold padLen; push_cast; omega
  have r27 : x1 1 27 = (padLen n / 6 : ℕ) := by
    simp [hx1, o1, runOps, Op.sem, vupd_apply, k45, k46, k13, h20]; unfold padLen; push_cast; omega
  have r28 : x1 1 28 = ((n + 1 : ℕ) : ℤ) := by
    simp [hx1, o1, runOps, Op.sem, vupd_apply, k11, h20]
  have rK : RegK x1 := ⟨by simp [hx1, o1, runOps, Op.sem, vupd_apply, k11],
    by simp [hx1, o1, runOps, Op.sem, vupd_apply, k12], by simp [hx1, o1, runOps, Op.sem, vupd_apply, k13],
    by simp [hx1, o1, runOps, Op.sem, vupd_apply, k44]⟩
  have rf : ∀ t i, t ≠ 1 → x1 t i = σ t i := fun t i ht => by
    simp [hx1, o1, runOps, Op.sem, vupd_apply, ht]
  have hpadV : padLen n ≤ V := by unfold padLen; clear * - hnV; omega
  refine Sem.seq' (R₁ := fun y => y = x1) ⟨by simp [Op.regs, o1], ?_, rfl, by norm_num [o1]⟩ ?_
  · have q1 : ((n : ℤ) + 3).toNat = n + 3 := by omega
    have q2 : ((n : ℤ) + 4).toNat = n + 4 := by omega
    have q3 : ((n : ℤ) + 5).toNat = n + 5 := by omega
    simp only [o1, okOps, Op.ok, Op.sem, vupd_apply]
    simp only [k10, k11, k12, k13, k14, k45, k46, k44, h20, Nat.reduceEqDiff, ↓reduceIte, true_and,
      and_true, false_and, and_false, show ((2 : ℤ)).toNat = 2 by rfl, e2, q1, q2, q3, e3, e4, e5]
    clear * - hb hτ hw hα hβ hnV hpadV hKV
    repeat' apply And.intro
    all_goals first
      | (apply hb; rw [abs_le]; constructor <;> omega)
      | (apply hb; exact hτ)
      | (apply hb; rw [abs_le]; constructor <;> push_cast <;> omega)
      | omega
  · rintro x rfl
    clear k10 k11 k12 k13 k14 k45 k46 k43 k51 k15 k48 k49 k41 k44 e2 e3 e4 e5 q1 q2 q3 hpad hinpV h2 hz h20
    refine Sem_st 19 V st1 x1 _ _ (by norm_num) (by omega) hVW (by omega) r99 (by simp [st1])
      (by simp [st1]) (by
        intro p hp
        simp only [st1, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
          refine ⟨by omega, ?_⟩ <;> simp only [r20, r21, r22, r23, r24, r25, r26, r27, r28] <;>
          first | exact hτ | (rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; push_cast; omega))
      (le_of_eq (by simp [st1]; norm_num)) ?_
    intro y s1 s2 s3 s4
    have g : ∀ p ∈ st1, y 19 p.2 = x1 1 p.1 := s1
    refine ⟨⟨by rw [s4 11 (by omega), rK.1], by rw [s4 12 (by omega), rK.2.1],
      by rw [s4 13 (by omega), rK.2.2.1], by rw [s4 44 (by omega), rK.2.2.2]⟩,
      by rw [s4 99 (by omega), r99], by rw [s4 20 (by omega), r20],
      by rw [g (20, 6) (by simp [st1]), r20], by rw [g (25, 5) (by simp [st1]), r25],
      by rw [g (21, 10) (by simp [st1]), r21], by rw [g (22, 7) (by simp [st1]), r22],
      by rw [g (23, 8) (by simp [st1]), r23], by rw [g (24, 9) (by simp [st1]), r24],
      by rw [g (26, 18) (by simp [st1]), r26], by rw [g (27, 39) (by simp [st1]), r27],
      by rw [g (28, 40) (by simp [st1]), r28],
      fun i hi => by rw [s2 i (by simpa [st1] using hi), rf 19 i (by omega)],
      fun t i h1 h2 => by rw [s3 t i h1 h2, rf t i h1]⟩

end MAIN1

end VM
end SubsetSumPartialMatch.SubsetSum


