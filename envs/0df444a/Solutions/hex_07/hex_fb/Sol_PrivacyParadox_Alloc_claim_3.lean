-- Prove2me | solution 1 for PrivacyParadox.Alloc.claim_3
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:38:45.657027+00:00
-- url     : https://prove2.me/submissions/5b8712c0-f1d5-43da-b7ef-f87e9cf2f36a

import Mathlib
import Definitions.hex_5a.hex_31.Def_PrivacyParadox_Alloc_Model

open PrivacyParadox.Alloc

namespace A_PP

lemma low (K m : ℕ) (h : m + 1 ≤ K) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (m + 1) K, f k = f (m + 1) + ∑ k ∈ Finset.Icc (m + 2) K, f k := by
  rw [Finset.Icc_eq_cons_Ioc h, Finset.sum_cons]
  congr 2
  ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega

lemma high (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), f k = ∑ k ∈ Finset.Icc 1 m, f k + f (m + 1) :=
  Finset.sum_Icc_succ_top (by omega) f

end A_PP

theorem solution (P : Prog) (hP : P.Standing)
    (hlo : P.Q 1 1 / P.R 1 1 ≤ (P.B / P.s - P.l) / (P.gam * P.theta))
    (hhi : (P.B / P.s - P.l) / (P.gam * P.theta) < P.Q P.K 1 / P.R P.K 1) :
    ∃ m ∈ Finset.Icc 1 (P.K - 1), ∃ z : ℝ, P.phi m / P.phi (m + 1) < z ∧ z ≤ 1 ∧
      P.Q m z / P.R m z = (P.B / P.s - P.l) / (P.gam * P.theta) := by
  obtain ⟨hK, hpos, hmono, -, hth0, hth1, hg0, hg1, hs, -⟩ := hP
  set T := (P.B / P.s - P.l) / (P.gam * P.theta)
  set g : ℕ → ℝ → ℝ := fun m z => P.Q m z / P.R m z with hg
  have hK2 : 2 ≤ P.K := by
    by_contra h
    have : P.K = 1 := by omega
    rw [this] at hhi; linarith
  have phipos : ∀ k, 1 ≤ k → k ≤ P.K → 0 < P.phi k := fun k h1 h2 =>
    (hpos k (Finset.mem_Icc.2 ⟨h1, h2⟩)).2
  have prpos : ∀ k, 1 ≤ k → k ≤ P.K → 0 < P.pr k := fun k h1 h2 =>
    (hpos k (Finset.mem_Icc.2 ⟨h1, h2⟩)).1
  have Rpos : ∀ m, 1 ≤ m → m + 1 ≤ P.K → ∀ z, 0 ≤ z → 0 < P.R m z := by
    intro m hm1 hm2 z hz
    have hA : 0 ≤ ∑ k ∈ Finset.Icc 1 m, P.pr k * P.phi k := Finset.sum_nonneg (fun k hk => by
      obtain ⟨a, b⟩ := Finset.mem_Icc.1 hk
      exact (mul_pos (prpos k a (by omega)) (phipos k a (by omega))).le)
    have hS : 0 < ∑ k ∈ Finset.Icc (m + 1) P.K, P.pr k := by
      apply Finset.sum_pos (fun k hk => by
        obtain ⟨a, b⟩ := Finset.mem_Icc.1 hk
        exact prpos k (by omega) b)
      exact ⟨P.K, Finset.mem_Icc.2 ⟨hm2, le_rfl⟩⟩
    have h1 : 0 ≤ z / P.phi m * ∑ k ∈ Finset.Icc 1 m, P.pr k * P.phi k :=
      mul_nonneg (div_nonneg hz (phipos m hm1 (by omega)).le) hA
    have h2 : 0 ≤ P.theta ^ 2 * (1 - P.theta) * (1 - P.gam) * P.s := by
      have : (0 : ℝ) ≤ P.s := Nat.cast_nonneg _
      have : 0 ≤ 1 - P.theta := by linarith
      have : 0 ≤ 1 - P.gam := by linarith
      positivity
    unfold Prog.R
    have := mul_pos (mul_pos two_pos hg0) (add_pos_of_nonneg_of_pos h1 hS)
    nlinarith
  -- key identity
  have key : ∀ m, 1 ≤ m → m + 1 ≤ P.K →
      g m (P.phi m / P.phi (m + 1)) = g (m + 1) 1 := by
    intro m hm1 hm2
    have p1 := phipos m hm1 (by omega)
    have p2 := phipos (m + 1) (by omega) hm2
    have hQ : P.Q m (P.phi m / P.phi (m + 1)) = P.Q (m + 1) 1 := by
      unfold Prog.Q
      rw [A_PP.low P.K m hm2, A_PP.high m]
      have e1 : P.phi m / (P.phi m / P.phi (m + 1)) = P.phi (m + 1) := by
        field_simp
      rw [e1, div_one]
      have e2 : Real.sqrt (P.phi (m + 1)) * Real.sqrt (P.phi (m + 1)) = P.phi (m + 1) :=
        Real.mul_self_sqrt p2.le
      have e3 : Finset.Icc (m + 1 + 1) P.K = Finset.Icc (m + 2) P.K := rfl
      rw [e3]
      linear_combination P.pr (m + 1) * e2
    have hR : P.R m (P.phi m / P.phi (m + 1)) = P.R (m + 1) 1 := by
      unfold Prog.R
      rw [A_PP.high m, A_PP.low P.K m hm2 (fun k => P.pr k)]
      have e3 : Finset.Icc (m + 1 + 1) P.K = Finset.Icc (m + 2) P.K := rfl
      rw [e3]
      field_simp
      ring
    simp only [hg, hQ, hR]
  -- choose m
  set S := (Finset.Icc 1 (P.K - 1)).filter (fun m => g m 1 ≤ T)
  have hSne : S.Nonempty := ⟨1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, hlo⟩⟩
  set m := S.max' hSne
  have hmS : m ∈ S := S.max'_mem hSne
  obtain ⟨hmI, hmT⟩ := Finset.mem_filter.1 hmS
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hmI
  have hnext : T < g (m + 1) 1 := by
    by_cases hc : m + 1 ≤ P.K - 1
    · by_contra hle
      have : m + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hc⟩, not_lt.1 hle⟩
      have := S.le_max' _ this
      omega
    · have : m + 1 = P.K := by omega
      rw [this]; exact hhi
  have p1 := phipos m hm1 (by omega)
  have p2 := phipos (m + 1) (by omega) (by omega)
  have hlt : P.phi m < P.phi (m + 1) :=
    hmono (Set.mem_Icc.2 ⟨hm1, by omega⟩) (Set.mem_Icc.2 ⟨by omega, by omega⟩) (by omega)
  set lo := P.phi m / P.phi (m + 1)
  have hlo0 : 0 < lo := div_pos p1 p2
  have hlo1 : lo < 1 := (div_lt_one p2).2 hlt
  have hcont : ContinuousOn (g m) (Set.Icc lo 1) := by
    apply ContinuousOn.div
    · unfold Prog.Q
      apply continuousOn_const.add
      apply ContinuousOn.mul _ continuousOn_const
      apply Real.continuous_sqrt.comp_continuousOn
      exact continuousOn_const.div continuousOn_id (fun z hz => (lt_of_lt_of_le hlo0 hz.1).ne')
    · unfold Prog.R
      fun_prop
    · intro z hz
      exact (Rpos m hm1 (by omega) z (hlo0.le.trans hz.1)).ne'
  have hmem : T ∈ Set.Icc (g m 1) (g m lo) := by
    refine ⟨hmT, ?_⟩
    rw [key m hm1 (by omega)]; exact hnext.le
  obtain ⟨z, hz, hzT⟩ := intermediate_value_Icc' hlo1.le hcont hmem
  refine ⟨m, hmI, z, lt_of_le_of_ne hz.1 ?_, hz.2, hzT⟩
  rintro rfl
  rw [key m hm1 (by omega)] at hzT
  linarith
