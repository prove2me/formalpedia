-- Prove2me | Definitions.hex_55.hex_9a.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_M
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_M
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T08:44:13.992032+00:00
-- url     : https://prove2.me/theorems/559abab8-ae90-4537-b158-fd20d3c15b9d
-- title:
--   ENUM library M: generic phase rule, exponents and the ternary code table (final part)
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
def P14LS : Stm := phS [(2, 0)] [(3, 67), (4, 62), (5, 8), (6, 68), (7, 63), (8, 9), (9, 77), (16, 15)]
  [(3, 100), (2, 101), (2, 102), (2, 103), (4, 104), (5, 105), (2, 106), (3, 107), (6, 108), (2, 109), (2, 110), (4, 111), (7, 112), (8, 113), (6, 114), (9, 115), (2, 116), (16, 117)] (.ops [])

theorem Sem_P14L (V : ℕ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19) (hK : 20 < K)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hV : 200 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P14LS σ (fun y => Keep σ y [] [100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] ∧
      ∀ k < 18, y 19 (100 + k) = ([σ 19 67, 0, 0, 0, σ 19 62, σ 19 8, 0, σ 19 67, σ 19 68, 0, 0, σ 19 62, σ 19 63, σ 19 9, σ 19 68, σ 19 77, 0, σ 19 15] : List ℤ).getD k 0)
      (((53 : ℕ) : ℝ) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  refine Sem.mono _ _ _ _ _ _ (Sem_phase [(2, 0)] [(3, 67), (4, 62), (5, 8), (6, 68), (7, 63), (8, 9), (9, 77), (16, 15)]
    [(3, 100), (2, 101), (2, 102), (2, 103), (4, 104), (5, 105), (2, 106), (3, 107), (6, 108), (2, 109), (2, 110), (4, 111), (7, 112), (8, 113), (6, 114), (9, 115), (2, 116), (16, 117)] (.ops []) []
    (fun _ => True) (fun i => ([σ 19 67, 0, 0, 0, σ 19 62, σ 19 8, 0, σ 19 67, σ 19 68, 0, 0, σ 19 62, σ 19 63, σ 19 9, σ 19 68, σ 19 77, 0, σ 19 15] : List ℤ).getD (i - 100) 0) V σ 0 hR h99 hK hVW hPFV (by omega)
    (by simp) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  subst hp; norm_num <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by simp, by omega⟩)
    (by decide) (fun _ _ _ _ => trivial) ?_
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by omega, ?_⟩ <;> simp [hPFV])
    (by decide)) ?_ ?_
  · intro x hS hL g hf
    have x3 : x 1 3 = σ 19 67 := hL (3, 67) (by simp)
    have x4 : x 1 4 = σ 19 62 := hL (4, 62) (by simp)
    have x5 : x 1 5 = σ 19 8 := hL (5, 8) (by simp)
    have x6 : x 1 6 = σ 19 68 := hL (6, 68) (by simp)
    have x7 : x 1 7 = σ 19 63 := hL (7, 63) (by simp)
    have x8 : x 1 8 = σ 19 9 := hL (8, 9) (by simp)
    have x9 : x 1 9 = σ 19 77 := hL (9, 77) (by simp)
    have x16 : x 1 16 = σ 19 15 := hL (16, 15) (by simp)
    have x2 : x 1 2 = 0 := hS (2, 0) (by simp)
    refine Sem_opsI _ _ _ _ (by simp) trivial ⟨?_, fun t i _ _ => rfl, fun r _ => rfl, trivial⟩
      (by norm_num)
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [runOps, x2, x3, x4, x5, x6, x7, x8, x9, x16]
  · intro y h; refine ⟨h.1, fun k hk => ?_⟩
    have := h.2.1 ((([3, 2, 2, 2, 4, 5, 2, 3, 6, 2, 2, 4, 7, 8, 6, 9, 2, 16] : List ℕ).getD k 0), 100 + k) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      interval_cases k <;> simp)
    rw [this]; congr 1; omega
  · norm_num <;> linarith

def P14RS : Stm := phS [(2, 0)] [(3, 69), (4, 39), (5, 61), (6, 65), (7, 79), (8, 75), (9, 71), (16, 64), (17, 66), (18, 80), (19, 76), (20, 78), (21, 7), (22, 16)]
  [(3, 120), (2, 121), (4, 122), (5, 123), (6, 124), (7, 125), (2, 126), (8, 127), (9, 128), (4, 129), (4, 130), (16, 131), (17, 132), (18, 133), (19, 134), (20, 135), (21, 136), (22, 137)] (.ops [])

theorem Sem_P14R (V : ℕ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19) (hK : 20 < K)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hV : 200 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P14RS σ (fun y => Keep σ y [] [120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] ∧
      ∀ k < 18, y 19 (120 + k) = ([σ 19 69, 0, σ 19 39, σ 19 61, σ 19 65, σ 19 79, 0, σ 19 75, σ 19 71, σ 19 39, σ 19 39, σ 19 64, σ 19 66, σ 19 80, σ 19 76, σ 19 78, σ 19 7, σ 19 16] : List ℤ).getD k 0)
      (((65 : ℕ) : ℝ) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  refine Sem.mono _ _ _ _ _ _ (Sem_phase [(2, 0)] [(3, 69), (4, 39), (5, 61), (6, 65), (7, 79), (8, 75), (9, 71), (16, 64), (17, 66), (18, 80), (19, 76), (20, 78), (21, 7), (22, 16)]
    [(3, 120), (2, 121), (4, 122), (5, 123), (6, 124), (7, 125), (2, 126), (8, 127), (9, 128), (4, 129), (4, 130), (16, 131), (17, 132), (18, 133), (19, 134), (20, 135), (21, 136), (22, 137)] (.ops []) []
    (fun _ => True) (fun i => ([σ 19 69, 0, σ 19 39, σ 19 61, σ 19 65, σ 19 79, 0, σ 19 75, σ 19 71, σ 19 39, σ 19 39, σ 19 64, σ 19 66, σ 19 80, σ 19 76, σ 19 78, σ 19 7, σ 19 16] : List ℤ).getD (i - 120) 0) V σ 0 hR h99 hK hVW hPFV (by omega)
    (by simp) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  subst hp; norm_num <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by simp, by omega⟩)
    (by decide) (fun _ _ _ _ => trivial) ?_
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by omega, ?_⟩ <;> simp [hPFV])
    (by decide)) ?_ ?_
  · intro x hS hL g hf
    have x3 : x 1 3 = σ 19 69 := hL (3, 69) (by simp)
    have x4 : x 1 4 = σ 19 39 := hL (4, 39) (by simp)
    have x5 : x 1 5 = σ 19 61 := hL (5, 61) (by simp)
    have x6 : x 1 6 = σ 19 65 := hL (6, 65) (by simp)
    have x7 : x 1 7 = σ 19 79 := hL (7, 79) (by simp)
    have x8 : x 1 8 = σ 19 75 := hL (8, 75) (by simp)
    have x9 : x 1 9 = σ 19 71 := hL (9, 71) (by simp)
    have x16 : x 1 16 = σ 19 64 := hL (16, 64) (by simp)
    have x17 : x 1 17 = σ 19 66 := hL (17, 66) (by simp)
    have x18 : x 1 18 = σ 19 80 := hL (18, 80) (by simp)
    have x19 : x 1 19 = σ 19 76 := hL (19, 76) (by simp)
    have x20 : x 1 20 = σ 19 78 := hL (20, 78) (by simp)
    have x21 : x 1 21 = σ 19 7 := hL (21, 7) (by simp)
    have x22 : x 1 22 = σ 19 16 := hL (22, 16) (by simp)
    have x2 : x 1 2 = 0 := hS (2, 0) (by simp)
    refine Sem_opsI _ _ _ _ (by simp) trivial ⟨?_, fun t i _ _ => rfl, fun r _ => rfl, trivial⟩
      (by norm_num)
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [runOps, x2, x3, x4, x5, x6, x7, x8, x9, x16, x17, x18, x19, x20, x21, x22]
  · intro y h; refine ⟨h.1, fun k hk => ?_⟩
    have := h.2.1 ((([3, 2, 4, 5, 6, 7, 2, 8, 9, 4, 4, 16, 17, 18, 19, 20, 21, 22] : List ℕ).getD k 0), 120 + k) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      interval_cases k <;> simp)
    rw [this]; congr 1; omega
  · norm_num <;> linarith

end MAIN4

end VM
end SubsetSumPartialMatch.SubsetSum


