-- Prove2me | Definitions.hex_7b.hex_52.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_O
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_O
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:51:04.140052+00:00
-- url     : https://prove2.me/theorems/7b520743-155a-54e3-908f-25842fbe3c8f
-- title:
--   ENUM library O: the abort branch and the output copies
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. The abort branch (output $[-1]$) and the loops copying the output records into the output frame.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_4f.hex_3c.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_N
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

section MAIN6
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem Sem.bud {a b : Stm} {σ : St} {R₁ R : St → Prop} {c₁ c : ℝ}
    (ha : Sem K Wb low a σ R₁ c₁) (hb : ∀ σ₁, R₁ σ₁ → Sem K Wb low b σ₁ R (c - c₁)) :
    Sem K Wb low (.seq a b) σ R c := by
  have := Sem.seq' ha hb; simpa using this

theorem keep_PFV {σ y : St} {fr idx : List ℕ} {V : ℕ} (hk : Keep σ y fr idx)
    (hσ : ∀ i, |σ 19 i| ≤ V) (hy : ∀ i ∈ idx, |y 19 i| ≤ V) : ∀ i, |y 19 i| ≤ V := fun i => by
  by_cases h : i ∈ idx
  · exact hy i h
  · rw [hk.2.2.1 i h]; exact hσ i

def c1S : Stm := phS [(5, 0), (7, 19), (8, 144), (9, 17), (1, 0), (6, 3)] [] [] cpS
def c2S : Stm := phS [(5, 0), (7, 3), (8, 0), (9, 17), (1, 3)] [(6, 145)] [] cpS
def c3S : Stm := phS [(5, 0), (7, 19), (8, 140), (9, 17), (6, 4)] [(1, 151)] [] cpS
def c4S : Stm := phS [(5, 0), (7, 15), (8, 0), (9, 17)] [(1, 147), (6, 148)] [] cpS
def c5S : Stm := phS [(5, 0), (7, 16), (8, 0), (9, 17)] [(1, 149), (6, 150)] [] cpS
def finS : Stm := .seq (.ops (ldOps [(31, 144)])) (.ops [.add 98 31 44, .set 99 17])

def P16N : Stm := .seq P16a (.seq c1S (.seq c2S (.seq c3S (.seq c4S (.seq c5S finS)))))

def abortS : Stm := .ops [.set 2 17, .set 3 0, .set 4 1, .wr 2 3 4, .set 3 1, .set 4 (-1),
  .wr 2 3 4, .set 98 0, .set 99 17]

def P16S : Stm := .ite 0 abortS P16N

theorem Sem_abort (V : ℕ) (σ : St) (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hV : 20 ≤ V) :
    Sem K Wb low abortS σ (fun y => y 1 98 = 0 ∧ y 1 99 = 17 ∧ y 17 0 = 1 ∧ y 17 1 = -1 ∧
      ∀ j, 2 ≤ j → y 17 j = σ 17 j) (((9 : ℕ) : ℝ) * U K Wb) := by
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  have hW1 : 1 ≤ Wb := le_trans (by unfold wordLen; omega) hVW
  refine Sem_opsI _ _ _ _ (by simp [abortS, Op.regs]) ?_ ⟨?_, ?_, ?_, ?_, fun j hj => ?_⟩
    (by norm_num [abortS])
  · simp only [abortS, okOps, Op.ok, Op.sem, vupd_apply, Nat.reduceEqDiff, ↓reduceIte, true_and,
      and_true, false_and, and_false]
    repeat' (first | apply And.intro | exact trivial)
    all_goals first | omega | exact hW1 | (apply hb; norm_num; omega) | norm_num
  all_goals simp [abortS, runOps, Op.sem, vupd_apply]
  omega

theorem Sem_P16N (n' w ℓ A B V : ℕ) (τ : ℤ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (h5 : σ 19 5 = n') (h10 : σ 19 10 = τ) (h7 : σ 19 7 = w) (h12 : σ 19 12 = ℓ)
    (h118 : σ 19 118 = A) (h138 : σ 19 138 = B) (h17 : ∀ j, σ 17 j = 0)
    (h3 : ∀ j, |σ 3 j| ≤ V) (h15 : ∀ j, |σ 15 j| ≤ V) (h16 : ∀ j, |σ 16 j| ≤ V)
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : A * n' + B * n' + n' + w + ℓ + A + B + 200 ≤ V) (hτ : |τ| ≤ V)
    (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P16N σ (fun y => y 1 98 = ((n' + 6 + (A + B) * n' : ℕ) : ℤ) ∧ y 1 99 = 17 ∧
      y 17 0 = ((n' + 6 + (A + B) * n' : ℕ) : ℤ) ∧ y 17 1 = n' ∧ y 17 2 = τ ∧
      (∀ j < n', y 17 (3 + j) = σ 3 j) ∧ y 17 (n' + 3) = w ∧ y 17 (n' + 4) = ℓ ∧
      y 17 (n' + 5) = A ∧ y 17 (n' + 6) = B ∧
      (∀ i < A * n', y 17 (n' + 7 + i) = σ 15 i) ∧
      (∀ i < B * n', y 17 (n' + 7 + A * n' + i) = σ 16 i) ∧ (∀ j, |y 17 j| ≤ V))
      (((7 * (n' + A * n' + B * n') + 200 : ℕ) : ℝ) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  have e1 : (n' + 6 + (A + B) * n') = A * n' + B * n' + n' + 6 := by ring
  unfold P16N
  refine Sem.bud (c₁ := ((60 : ℕ) : ℝ) * U K Wb)
    (Sem_P16a n' w ℓ A B V τ σ hR h99 h5 h10 h7 h12 h118 h138 hK hVW hV hτ hPFV) ?_
  rintro y1 ⟨k1, a140, a141, a142, a143, a144, a145, a146, a147, a148, a149, a150, a151⟩
  have P1 : ∀ i, |y1 19 i| ≤ V := keep_PFV k1 hPFV (by
    intro i hi; simp only [St16a, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [a140, a141, a142, a143, a144, a145, a146, a147, a148, a149, a150, a151] <;>
      first | exact hτ | (rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; norm_cast; rw [e1]; clear * - hV; omega) |
        (rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; norm_cast; clear * - hV; omega))
  have y1f : ∀ t i, t ≠ 1 → t ≠ 19 → y1 t i = σ t i := fun t i h1 h2 => k1.2.2.2 t i h1 h2 (by simp)

  refine Sem.bud (c₁ := ((6 + 2 * 0 + 7 * 3 + 7 : ℕ) : ℝ) * U K Wb)
    (Sem.cost_mono (Sem_cpPh [(5, 0), (7, 19), (8, 144), (9, 17), (1, 0), (6, 3)] [] 19 144 17 0 3
      V y1 k1.1 k1.2.1 hK hVW P1 (by omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
      (by simp) (by decide)
      (fun x hS _ => ⟨hS (5, 0) (by simp), hS (6, 3) (by simp), hS (7, 19) (by simp),
        hS (8, 144) (by simp), hS (9, 17) (by simp), hS (1, 0) (by simp)⟩)
      (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (fun i _ => P1 _) (by omega)) (le_of_eq (by simp; ring))) ?_
  rintro y2 ⟨k2, e2⟩
  have P2 : ∀ i, |y2 19 i| ≤ V := keep_PFV k2 P1 (by simp)
  have y2p : ∀ i, y2 19 i = y1 19 i := fun i => k2.2.2.1 i (by simp)
  have y2f : ∀ t i, t ≠ 1 → t ≠ 19 → t ≠ 17 → y2 t i = σ t i := fun t i h1 h2 h3 => by
    rw [k2.2.2.2 t i h1 h2 (by simpa using h3), y1f t i h1 h2]

  refine Sem.bud (c₁ := ((5 + 2 * 1 + 7 * n' + 7 : ℕ) : ℝ) * U K Wb)
    (Sem.cost_mono (Sem_cpPh [(5, 0), (7, 3), (8, 0), (9, 17), (1, 3)] [(6, 145)] 3 0 17 3 n'
      V y2 k2.1 k2.2.1 hK hVW P2 (by omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp; exact ⟨by omega, by simp, by omega⟩)
      (by decide)
      (fun x hS hL => ⟨hS (5, 0) (by simp), by rw [hL (6, 145) (by simp), y2p, a145],
        hS (7, 3) (by simp), hS (8, 0) (by simp), hS (9, 17) (by simp), hS (1, 3) (by simp)⟩)
      (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (fun i _ => by rw [y2f 3 _ (by norm_num) (by norm_num) (by norm_num)]; exact h3 _)
      (by omega)) (le_of_eq (by simp; ring))) ?_
  rintro y3 ⟨k3, e3⟩
  have P3 : ∀ i, |y3 19 i| ≤ V := keep_PFV k3 P2 (by simp)
  have y3p : ∀ i, y3 19 i = y1 19 i := fun i => by rw [k3.2.2.1 i (by simp), y2p]
  have y3f : ∀ t i, t ≠ 1 → t ≠ 19 → t ≠ 17 → y3 t i = σ t i := fun t i h1 h2 h3 => by
    rw [k3.2.2.2 t i h1 h2 (by simpa using h3), y2f t i h1 h2 h3]

  refine Sem.bud (c₁ := ((5 + 2 * 1 + 7 * 4 + 7 : ℕ) : ℝ) * U K Wb)
    (Sem.cost_mono (Sem_cpPh [(5, 0), (7, 19), (8, 140), (9, 17), (6, 4)] [(1, 151)] 19 140 17
      (n' + 3) 4 V y3 k3.1 k3.2.1 hK hVW P3 (by omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp; exact ⟨by omega, by simp, by omega⟩)
      (by decide)
      (fun x hS hL => ⟨hS (5, 0) (by simp), hS (6, 4) (by simp), hS (7, 19) (by simp),
        hS (8, 140) (by simp), hS (9, 17) (by simp), by rw [hL (1, 151) (by simp), y3p, a151]⟩)
      (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (fun i _ => P3 _) (by omega)) (le_of_eq (by simp; ring))) ?_
  rintro y4 ⟨k4, e4⟩
  have P4 : ∀ i, |y4 19 i| ≤ V := keep_PFV k4 P3 (by simp)
  have y4p : ∀ i, y4 19 i = y1 19 i := fun i => by rw [k4.2.2.1 i (by simp), y3p]
  have y4f : ∀ t i, t ≠ 1 → t ≠ 19 → t ≠ 17 → y4 t i = σ t i := fun t i h1 h2 h3 => by
    rw [k4.2.2.2 t i h1 h2 (by simpa using h3), y3f t i h1 h2 h3]

  refine Sem.bud (c₁ := ((4 + 2 * 2 + 7 * (A * n') + 7 : ℕ) : ℝ) * U K Wb)
    (Sem.cost_mono (Sem_cpPh [(5, 0), (7, 15), (8, 0), (9, 17)] [(1, 147), (6, 148)] 15 0 17
      (n' + 7) (A * n') V y4 k4.1 k4.2.1 hK hVW P4 (by omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> simp <;> omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> exact ⟨by omega, by simp, by omega⟩)
      (by decide)
      (fun x hS hL => ⟨hS (5, 0) (by simp), by rw [hL (6, 148) (by simp), y4p, a148],
        hS (7, 15) (by simp), hS (8, 0) (by simp), hS (9, 17) (by simp),
        by rw [hL (1, 147) (by simp), y4p, a147]⟩)
      (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (fun i _ => by rw [y4f 15 _ (by norm_num) (by norm_num) (by norm_num)]; exact h15 _)
      (by omega)) (le_of_eq (by simp; ring))) ?_
  rintro y5 ⟨k5, e5⟩
  have P5 : ∀ i, |y5 19 i| ≤ V := keep_PFV k5 P4 (by simp)
  have y5p : ∀ i, y5 19 i = y1 19 i := fun i => by rw [k5.2.2.1 i (by simp), y4p]
  have y5f : ∀ t i, t ≠ 1 → t ≠ 19 → t ≠ 17 → y5 t i = σ t i := fun t i h1 h2 h3 => by
    rw [k5.2.2.2 t i h1 h2 (by simpa using h3), y4f t i h1 h2 h3]

  refine Sem.bud (c₁ := ((4 + 2 * 2 + 7 * (B * n') + 7 : ℕ) : ℝ) * U K Wb)
    (Sem.cost_mono (Sem_cpPh [(5, 0), (7, 16), (8, 0), (9, 17)] [(1, 149), (6, 150)] 16 0 17
      (n' + 7 + A * n') (B * n') V y5 k5.1 k5.2.1 hK hVW P5 (by omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> simp <;> omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> exact ⟨by omega, by simp, by omega⟩)
      (by decide)
      (fun x hS hL => ⟨hS (5, 0) (by simp), by rw [hL (6, 150) (by simp), y5p, a150],
        hS (7, 16) (by simp), hS (8, 0) (by simp), hS (9, 17) (by simp),
        by rw [hL (1, 149) (by simp), y5p, a149]⟩)
      (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (fun i _ => by rw [y5f 16 _ (by norm_num) (by norm_num) (by norm_num)]; exact h16 _)
      (by omega)) (le_of_eq (by simp; ring))) ?_
  rintro y6 ⟨k6, e6⟩
  have y6p : ∀ i, y6 19 i = y1 19 i := fun i => by rw [k6.2.2.1 i (by simp), y5p]

  have F : ∀ j, y6 17 j = if n' + 7 + A * n' ≤ j ∧ j < n' + 7 + A * n' + B * n' then
      σ 16 (j - (n' + 7 + A * n')) else if n' + 7 ≤ j ∧ j < n' + 7 + A * n' then
      σ 15 (j - (n' + 7)) else if n' + 3 ≤ j ∧ j < n' + 3 + 4 then y1 19 (140 + (j - (n' + 3)))
      else if 3 ≤ j ∧ j < 3 + n' then σ 3 (j - 3) else if j < 3 then y1 19 (144 + j) else 0 := by
    intro j
    rw [e6, y5f 16 _ (by norm_num) (by norm_num) (by norm_num), e5,
      y4f 15 _ (by norm_num) (by norm_num) (by norm_num), e4, y3p, e3,
      y2f 3 _ (by norm_num) (by norm_num) (by norm_num), e2, y1f 17 _ (by norm_num) (by norm_num),
      h17]
    simp only [zero_add, Nat.zero_le, true_and, Nat.sub_zero]
  have r140 : ∀ k, k < 4 → y1 19 (140 + k) = [(w : ℤ), ℓ, A, B].getD k 0 := by
    intro k hk; interval_cases k <;> simp [a140, a141, a142, a143]

  refine Sem.bud (c₁ := ((2 : ℕ) : ℝ) * U K Wb) (Sem_slK 19 V [] [(31, 144)] y6 _ (by norm_num) (by omega) hVW (by omega)
    k6.2.1 (by simp) (by simp) (by simp) (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        exact ⟨by omega, by rw [y6p]; exact P1 _⟩) (by norm_num)) ?_
  rintro x ⟨-, hLx, hrx, hfx⟩
  have x31 : x 1 31 = ((n' + 6 + (A + B) * n' : ℕ) : ℤ) := by
    rw [hLx (31, 144) (by simp), y6p, a144]
  have x44 : x 1 44 = 0 := by
    rw [hrx 44 (by omega) (by simp) (by simp), k6.1.2.2.2]
  have hW1 : 1 ≤ Wb := le_trans (by unfold wordLen; omega) hVW
  refine Sem.cost_mono (c := ((2 : ℕ) : ℝ) * U K Wb) (Sem_opsI _ _ _ _ (by simp [Op.regs]) ?_
    ⟨?_, ?_, ?_⟩ (by norm_num)) ?_
  · simp only [okOps, Op.ok, Op.sem, vupd_apply, x31, x44]
    refine ⟨⟨wlV hVW (by rw [abs_of_nonneg (by positivity)]; norm_cast; rw [e1]; omega),
      wlV hVW (by simp)⟩, wlV hVW (by norm_num; omega), trivial⟩
  · simp [runOps, Op.sem, vupd_apply, x31, x44]
  · simp [runOps, Op.sem, vupd_apply]
  · have G : ∀ j, runOps low [.add 98 31 44, .set 99 17] x 17 j = y6 17 j := fun j => by
      simp [runOps, Op.sem, vupd_apply, hfx 17 j (by norm_num)]
    simp only [G, F]
    refine ⟨?_, ?_, ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun j => ?_⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp [a144]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp [a145]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp [a146]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show n' + 3 - (n' + 3) = 0 by omega,
        r140 0 (by norm_num)]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show n' + 4 - (n' + 3) = 1 by omega,
        r140 1 (by norm_num)]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show n' + 5 - (n' + 3) = 2 by omega,
        r140 2 (by norm_num)]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show n' + 6 - (n' + 3) = 3 by omega,
        r140 3 (by norm_num)]; rfl
    · rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
    · rw [if_pos (by omega)]; congr 1; omega
    · split_ifs
      · exact h16 _
      · exact h15 _
      · exact P1 _
      · exact h3 _
      · exact P1 _
      · simp
  · have hA : (0 : ℝ) ≤ (A : ℝ) * n' := by positivity
    have hB : (0 : ℝ) ≤ (B : ℝ) * n' := by positivity
    have hn : (0 : ℝ) ≤ (n' : ℝ) := by positivity
    push_cast; nlinarith [mul_nonneg hA hU, mul_nonneg hB hU, mul_nonneg hn hU]

end MAIN6

end VM
end SubsetSumPartialMatch.SubsetSum


