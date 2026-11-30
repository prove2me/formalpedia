-- Prove2me | Definitions.hex_a2.hex_06.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_MC
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_MC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:14:49.231266+00:00
-- url     : https://prove2.me/theorems/a2068fbd-055a-5155-8d94-324154d091a8
-- title:
--   ENUM library MC: parameter phases, part 3
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. A generic rule for a phase that loads its parameters, runs a loop and stores its results; the phases computing the exponents of the half lists, the powers $2^m$, $3^m$, binomial coefficients, the table of base-3 codes with at most $w$ nonzero digits, the caps and the parameter blocks of the two sides.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_df.hex_66.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_MA
set_option maxHeartbeats 1000000
namespace SubsetSumPartialMatch.SubsetSum
namespace VM
section MAIN4
variable {K Wb : ℕ} {low : ℕ → ℤ}

def o13 : List Op := [.mul 21 2 2, .mul 21 21 20, .mul 22 4 5, .mul 22 21 22, .div 22 22 3,
  .mul 23 6 7, .mul 23 23 8, .mul 23 23 9, .mul 23 21 23, .div 23 23 3,
  .mul 24 16 6, .mul 25 16 7, .mul 26 5 12, .mul 27 25 12, .sub 28 44 17, .mul 29 17 19,
  .add 29 29 18]

def L13 : List (ℕ × ℕ) := [(2, 5), (3, 60), (4, 67), (5, 68), (6, 69), (7, 71), (8, 72), (9, 74),
  (16, 17), (17, 8), (18, 9), (19, 10)]

def St13 : List (ℕ × ℕ) := [(22, 15), (23, 16), (24, 75), (25, 76), (26, 77), (27, 78), (28, 79),
  (29, 80)]

def P13S : Stm := phS [(20, 16)] L13 St13 (.ops o13)

theorem Sem_P13 (n' t a1 a2 b1 b2 pw bn nt α β V : ℕ) (τ : ℤ) (σ : St) (hR : RegK σ)
    (h99 : σ 1 99 = 19)
    (h5 : σ 19 5 = n') (h60 : σ 19 60 = t) (h67 : σ 19 67 = a1) (h68 : σ 19 68 = a2)
    (h69 : σ 19 69 = b1) (h71 : σ 19 71 = b2) (h72 : σ 19 72 = pw) (h74 : σ 19 74 = bn)
    (h17 : σ 19 17 = nt) (h8 : σ 19 8 = α) (h9 : σ 19 9 = β) (h10 : σ 19 10 = τ)
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : n' * n' * 16 + a1 * a2 + n' * n' * 16 * (a1 * a2) + b1 * b2 + b1 * b2 * pw +
      b1 * b2 * pw * bn + n' * n' * 16 * (b1 * b2 * pw * bn) + nt * b1 + nt * b2 * 2 + a2 * 2 +
      α + β + n' + t + a1 + a2 + b1 + b2 + pw + bn + nt + 100 ≤ V)
    (hτ0 : |τ| ≤ V) (hτ1 : |(α : ℤ) * τ| + β ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P13S σ (fun y => Keep σ y [] [15, 16, 75, 76, 77, 78, 79, 80] ∧
      y 19 15 = ((n' * n' * 16 * (a1 * a2) / t : ℕ) : ℤ) ∧
      y 19 16 = ((n' * n' * 16 * (b1 * b2 * pw * bn) / t : ℕ) : ℤ) ∧
      y 19 75 = ((nt * b1 : ℕ) : ℤ) ∧ y 19 76 = ((nt * b2 : ℕ) : ℤ) ∧
      y 19 77 = ((a2 * 2 : ℕ) : ℤ) ∧ y 19 78 = ((nt * b2 * 2 : ℕ) : ℤ) ∧
      y 19 79 = -(α : ℤ) ∧ y 19 80 = (α : ℤ) * τ + β)
      (((60 : ℕ) : ℝ) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  have hab : |(α : ℤ) * τ| ≤ V := by have := abs_nonneg ((α : ℤ) * τ); linarith
  set v : ℕ → ℤ := fun i => if i = 15 then ((n' * n' * 16 * (a1 * a2) / t : ℕ) : ℤ) else
    if i = 16 then ((n' * n' * 16 * (b1 * b2 * pw * bn) / t : ℕ) : ℤ) else
    if i = 75 then ((nt * b1 : ℕ) : ℤ) else if i = 76 then ((nt * b2 : ℕ) : ℤ) else
    if i = 77 then ((a2 * 2 : ℕ) : ℤ) else if i = 78 then ((nt * b2 * 2 : ℕ) : ℤ) else
    if i = 79 then -(α : ℤ) else (α : ℤ) * τ + β with hv
  have hd1 : n' * n' * 16 * (a1 * a2) / t ≤ n' * n' * 16 * (a1 * a2) := Nat.div_le_self _ _
  have hd2 : n' * n' * 16 * (b1 * b2 * pw * bn) / t ≤ n' * n' * 16 * (b1 * b2 * pw * bn) :=
    Nat.div_le_self _ _
  refine Sem.mono _ _ _ _ _ _ (Sem_phase [(20, 16)] L13 St13 (.ops o13) []
    (fun _ => True) v V σ (((17 : ℕ) : ℝ) * U K Wb) hR h99 hK hVW hPFV (by omega) (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; norm_num <;> omega)
    (by intro p hp; simp only [L13, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by omega, by simp, by omega⟩)
    (by decide) (fun _ _ _ _ => trivial) ?_
    (by intro s hs; simp only [St13, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨by norm_num, by omega, ?_⟩ <;> simp only [hv, Nat.reduceEqDiff, ↓reduceIte]
        all_goals first
          | (rw [abs_neg, Nat.abs_cast]; norm_cast; omega)
          | (rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; norm_cast; omega)
          | omega
          | (calc |(α : ℤ) * τ + β| ≤ |(α : ℤ) * τ| + |(β : ℤ)| := abs_add_le _ _
              _ ≤ V := by rw [Nat.abs_cast]; exact hτ1))
    (by decide)) (fun y h => ⟨h.1, h.2.1 (22, 15) (by simp [St13]), h.2.1 (23, 16) (by simp [St13]),
      h.2.1 (24, 75) (by simp [St13]), h.2.1 (25, 76) (by simp [St13]),
      h.2.1 (26, 77) (by simp [St13]), h.2.1 (27, 78) (by simp [St13]),
      h.2.1 (28, 79) (by simp [St13]), h.2.1 (29, 80) (by simp [St13])⟩) ?_
  · intro x hS hL g hf
    have xl : ∀ p ∈ L13, x 1 p.1 = σ 19 p.2 := hL
    have x2 : x 1 2 = n' := by rw [xl (2, 5) (by simp [L13]), h5]
    have x3 : x 1 3 = t := by rw [xl (3, 60) (by simp [L13]), h60]
    have x4 : x 1 4 = a1 := by rw [xl (4, 67) (by simp [L13]), h67]
    have x5 : x 1 5 = a2 := by rw [xl (5, 68) (by simp [L13]), h68]
    have x6 : x 1 6 = b1 := by rw [xl (6, 69) (by simp [L13]), h69]
    have x7 : x 1 7 = b2 := by rw [xl (7, 71) (by simp [L13]), h71]
    have x8 : x 1 8 = pw := by rw [xl (8, 72) (by simp [L13]), h72]
    have x9 : x 1 9 = bn := by rw [xl (9, 74) (by simp [L13]), h74]
    have x16 : x 1 16 = nt := by rw [xl (16, 17) (by simp [L13]), h17]
    have x17 : x 1 17 = α := by rw [xl (17, 8) (by simp [L13]), h8]
    have x18 : x 1 18 = β := by rw [xl (18, 9) (by simp [L13]), h9]
    have x19 : x 1 19 = τ := by rw [xl (19, 10) (by simp [L13]), h10]
    have x20 : x 1 20 = 16 := hS (20, 16) (by simp)
    have x12 : x 1 12 = 2 := by rw [g 12 (by simp), hR.2.1]
    have x44 : x 1 44 = 0 := by rw [g 44 (by simp), hR.2.2.2]
    refine Sem_opsI _ _ _ _ (by simp [o13, Op.regs]) ?_ ⟨?_, ?_, ?_, trivial⟩ (by norm_num [o13])
    · simp only [o13, okOps, Op.ok, Op.sem, vupd_apply, Nat.reduceEqDiff, ↓reduceIte, true_and,
        and_true, false_and, and_false, x2, x3, x4, x5, x6, x7, x8, x9, x16, x17, x18, x19, x20,
        x12, x44]
      clear * - hV hτ0 hτ1 hab hd1 hd2 hVW hK
      repeat' (first | apply And.intro | exact trivial)
      all_goals apply wlV hVW
      all_goals first
        | assumption
        | (rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; norm_cast; omega)
        | (norm_num; omega)
        | (rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; norm_cast; push_cast [Int.natCast_div]; omega)
    · intro s hs; simp only [St13, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hv, o13, runOps, Op.sem, vupd_apply, Nat.reduceEqDiff, ↓reduceIte, true_and,
          and_true, false_and, and_false, x2, x3, x4, x5, x6, x7, x8, x9, x16, x17, x18,
          x19, x20, x12, x44] <;> push_cast <;> ring
    · intro t' i ht _; simp [o13, runOps, Op.sem, vupd_apply, ht]
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [o13, runOps, Op.sem, vupd_apply]
  · rw [show L13.length = 12 from rfl, show St13.length = 8 from rfl]; norm_num; linarith

end MAIN4
end VM
end SubsetSumPartialMatch.SubsetSum


