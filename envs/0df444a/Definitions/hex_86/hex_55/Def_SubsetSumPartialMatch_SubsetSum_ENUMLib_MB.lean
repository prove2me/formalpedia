-- Prove2me | Definitions.hex_86.hex_55.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_MB
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_MB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T08:46:22.790051+00:00
-- url     : https://prove2.me/theorems/8655fe82-f717-40e5-a85b-cf842c641f7a
-- title:
--   ENUM library MB: parameter phases, part 2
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

def P12S : Stm :=
  phS [(67, 6), (76, 3), (82, 0), (84, 8), (80, 0)] [(83, 7), (87, 39), (81, 73)] [(82, 17)] tcS

theorem Sem_P12 (tl w V Zmax : ℕ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (h7 : σ 19 7 = w) (h39 : σ 19 39 = tl) (h73 : σ 19 73 = ((3 ^ tl : ℕ) : ℤ))
    (hZ : ∀ i, |σ 3 i| ≤ Zmax) (hT0 : ∀ i, σ 8 i = 0)
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 3 ^ tl + tl + Zmax + tl * Zmax + tl + w + 120 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P12S σ (fun y => Keep σ y [8, 6] [17] ∧
      y 19 17 = (tcodes tl w).length ∧ ∀ i, y 8 i = (tcodes tl w).getD i 0)
      (((3 ^ tl + 1) * (18 * tl + 40) + 20 : ℕ) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  have hlen : (tcodes tl w).length ≤ 3 ^ tl := by
    unfold tcodes; exact (List.length_filter_le _ _).trans (by simp)
  refine Sem.mono _ _ _ _ _ _ (Sem_phase [(67, 6), (76, 3), (82, 0), (84, 8), (80, 0)]
    [(83, 7), (87, 39), (81, 73)] [(82, 17)] tcS [8, 6]
    (fun y => ∀ i, y 8 i = (tcodes tl w).getD i 0) (fun _ => ((tcodes tl w).length : ℤ)) V σ
    ((3 ^ tl + 1) * ((9 * U K Wb + ((tl + 1) * (15 * U K Wb + 3 * U K Wb) +
        (2 * U K Wb + (U K Wb + 2 * U K Wb)))) + 3 * U K Wb))
    hR h99 hK hVW hPFV (by omega) (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact ⟨by omega, by simp, by omega⟩)
    (by decide) (fun y y' h hy i => by rw [h 8 i (by omega) (by omega)]; exact hy i) ?_
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
        refine ⟨by norm_num, by omega, ?_⟩
        rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (by omega : (tcodes tl w).length ≤ V))
    (by simp)) (fun y h => ⟨h.1, h.2.1 (82, 17) (by simp), h.2.2⟩) ?_
  · intro x hS hL g hf
    have hx : ∀ p ∈ [(67, (6 : ℤ)), (76, 3), (82, 0), (84, 8), (80, 0)], x 1 p.1 = p.2 := hS
    refine Sem.post_mono (Sem_tc tl w 8 6 3 V Zmax x (by norm_num) (by omega) (by omega)
      (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (fun i => by rw [hf 3 i (by omega)]; exact hZ i) (fun i => by rw [hf 8 i (by omega)]; exact hT0 i)
      hVW (by omega) (by rw [g 11 (by simp), hR.1]) (by rw [g 12 (by simp), hR.2.1])
      (by rw [g 13 (by simp), hR.2.2.1]) (by rw [g 44 (by simp), hR.2.2.2])
      (hx (67, 6) (by simp)) (hx (76, 3) (by simp)) (hx (82, 0) (by simp))
      (by rw [hL (83, 7) (by simp), h7]) (hx (84, 8) (by simp))
      (by rw [hL (87, 39) (by simp), h39]) (hx (80, 0) (by simp))
      (by rw [hL (81, 73) (by simp), h73])) ?_
    rintro y ⟨y82, y8, yf, yr⟩
    refine ⟨fun s hs => ?_, fun t i ht h' => ?_, fun r hr => yr r ?_, y8⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; exact y82
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h'
      exact yf t i ht h'.1 h'.2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  · have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ tl := by positivity
    have ht : (0 : ℝ) ≤ (tl : ℝ) := by positivity
    norm_num; nlinarith [mul_nonneg h3 ht, mul_nonneg h3 hU, mul_nonneg (mul_nonneg h3 ht) hU,
      mul_nonneg ht hU]

end MAIN4
end VM
end SubsetSumPartialMatch.SubsetSum


