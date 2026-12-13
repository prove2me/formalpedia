-- Prove2me | solution 1 for Helfgott.typeII_a1_mainbound_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T15:54:05.812549+00:00
-- url     : https://prove2.me/submissions/09d2ab97-5f9a-4d4f-a2bd-79aeaf0fb05f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_cd.hex_22.Thm_TernaryGoldbach_MinorArcs_typeII_a1_book
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_2a.hex_6d.Def_TG29b
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs

theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hqa : z ^ (1 / 3 : ℝ) / 6 < (q : ℝ))
    (h16 : 16 * (q : ℝ) ≤ z / (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)) :
    ‖Helfgott.typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      (√(12 * a1F0 (Real.log (z ^ (1 / 3 : ℝ))) * a1X0 (Real.log (z ^ (1 / 3 : ℝ))) * a1B0 (Real.log (z ^ (1 / 3 : ℝ)))) + a1SEC (Real.log (z ^ (1 / 3 : ℝ)))) * ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by
  let T : ℝ := z ^ (1 / 3 : ℝ)
  have hz0 : 0 ≤ z := by linarith
  have hT3 : T ^ 3 = z := by
    dsimp [T]
    have h := (Real.rpow_mul hz0 (1 / 3 : ℝ) (3 : ℝ))
    rw [show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one] at h
    simpa using h.symm
  have hT0 : 0 < T := by
    dsimp [T]; exact Real.rpow_pos_of_pos (by linarith) _
  have hT6 : 6e6 ≤ T := by
    dsimp [T]
    have hT3le : (6e6 : ℝ) ^ 3 ≤ z := by
      have : (6e6 : ℝ) ^ 3 ≤ 2.16e20 := by norm_num
      linarith
    have h6pos : 0 < (6e6 : ℝ) := by norm_num
    have hzr : 0 < z := by linarith
    have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (6e6 : ℝ) ^ 3) hT3le (by norm_num : 0 ≤ (1 / 3 : ℝ))
    have h6cube : ((6e6 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 6e6 := by
      have := (Real.rpow_mul (by norm_num : 0 ≤ (6e6 : ℝ)) (3 : ℝ) (1 / 3 : ℝ))
      rw [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at this
      simpa using this.symm
    rwa [h6cube] at h
  obtain ⟨θ, hθ⟩ := Quot.exists_rep α
  have hθadd : (θ + θ : AddCircle (1 : ℝ)) = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hθ.symm] at happrox
    exact happrox
  have hk : ∃ k : ℤ, 2 * θ - ((a : ℝ) / (q : ℝ) + δ / z) = k := by
    have h' := (QuotientAddGroup.eq_iff_sub_mem (N := AddSubgroup.zmultiples (1 : ℝ))).mp hθadd
    rw [AddSubgroup.mem_zmultiples_iff] at h'
    rcases h' with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simpa [zsmul_eq_mul, two_mul] using hk.symm
  have hδz : δ / z = δ / (T ^ 3) := by rw [hT3]
  have hApprox : Approx2 θ (T ^ 3) δ a q (Q2 T) := by
    refine ⟨hq1, hcop, ?_, ?_, ?_⟩
    · rcases hk with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hδz' : δ / (T ^ 3) = δ / z := hδz.symm
      rw [hδz']
      linarith
    · rw [hT3]
      have hz23 : z ^ (2 / 3 : ℝ) = T ^ 2 := by
        dsimp [T]
        have h := (Real.rpow_mul hz0 (1 / 3 : ℝ) (2 : ℝ))
        rw [show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num] at h
        simpa using h
      rw [show Q2 T = z ^ (2 / 3 : ℝ) / 349 by unfold Q2; rw [hz23]]
      exact hδ
    · have hz23 : z ^ (2 / 3 : ℝ) = T ^ 2 := by
        dsimp [T]
        have h := (Real.rpow_mul hz0 (1 / 3 : ℝ) (2 : ℝ))
        rw [show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num] at h
        simpa using h
      have hQ2 : Q2 T = z ^ (2 / 3 : ℝ) / 349 := by
        unfold Q2; rw [hz23]
      rw [hQ2]
      exact hqQ
  have hU : Nat.floor (1225 * T) = U2 T := by
    dsimp [U2]
  have hV : Nat.floor (T / 3) = V2 T := by
    dsimp [V2]
  have hT3c : (T ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = T := by
    have hm := Real.rpow_mul (le_of_lt hT0) (3 : ℝ) (1 / 3 : ℝ)
    rw [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hm
    simpa [Real.rpow_natCast] using hm.symm
  have hq16 : 16 * (q : ℝ) ≤ T ^ 3 / (U2 T : ℝ) := by
    rw [← hT3] at h16
    rw [hT3c] at h16
    rw [hU] at h16
    exact h16
  have hq : T / 6 < (q : ℝ) := by
    dsimp [T] at hqa ⊢
    exact hqa
  have hαθ : α = (θ : AddCircle (1 : ℝ)) := hθ.symm
  have hUc : Nat.floor (1225 * T) = U2 T := hU
  have hVc : Nat.floor (T / 3) = V2 T := hV
  rw [hαθ] at ⊢
  rw [← hT3] at ⊢
  rw [hT3c] at ⊢
  rw [hUc] at ⊢
  rw [hVc] at ⊢
  exact TernaryGoldbach.MinorArcs.typeII_a1_book hT6 hApprox hq hq16
