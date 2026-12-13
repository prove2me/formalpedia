-- Prove2me | Definitions.hex_b9.hex_f9.Def_BookIIWrap
-- name    : BookIIWrap
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:55:38.440988+00:00
-- url     : https://prove2.me/theorems/b9f91832-c57f-5192-a795-f7f749bd8b8e
-- title:
--   Type I port chunk BookIIWrap
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: BookIIWrap
-- source:
--   https://github.com/calr3/ternary-goldbach

import Mathlib
import Definitions.hex_63.hex_05.Def_BookBridgeII
import Definitions.hex_ea.hex_33.Def_TG31b_core2
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical
open Finset

namespace TernaryGoldbach.SecondBook
open TernaryGoldbach.MinorArcs
open Real

open TernaryGoldbach.MinorArcs

open Real

/-- Second case of the approximation split. -/
def SecondCase (T δ : ℝ) (q : ℕ) : Prop :=
  T / 6 < q ∨ ((q : ℝ) ≤ T / 6 ∧ 8 < |δ| ∧ 8 * (T / 6) < |δ| * q)

theorem etaTwo_second_case_typeII_book (hRamare : TernaryGoldbach.RamareMoebius)
    (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖Helfgott.typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *
        ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by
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
  have hSecond : SecondCase T δ q := by
    rcases hcase with hc | hc
    · left
      dsimp [T] at hc ⊢
      exact hc
    · right
      rcases hc with ⟨hc1, hc2, hc3⟩
      refine ⟨?_, hc2, ?_⟩
      · dsimp [T] at hc1 ⊢; exact hc1
      · dsimp [T] at hc3 ⊢; exact hc3
  haveI : Fact TernaryGoldbach.PlattGRH := ⟨WeakGoldbach.platt_grh_verification⟩
  haveI : Fact TernaryGoldbach.RamareMoebius := ⟨hRamare⟩
  have hI := typeII_second hT6 hApprox hSecond
  have hT3pos : 0 < T ^ 3 := by positivity
  have hbridge := Bridge.typeII_coe θ (T ^ 3) (U2 T) (V2 T) hT3pos
  have hαθ : α = (θ : AddCircle (1 : ℝ)) := hθ.symm
  have hT3c : (T ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = T := by
    have hm := Real.rpow_mul (le_of_lt hT0) (3 : ℝ) (1 / 3 : ℝ)
    rw [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hm
    simpa [Real.rpow_natCast] using hm.symm
  have hU : Nat.floor (1225 * T) = U2 T := by
    dsimp [U2]
  have hUc : Nat.floor (1225 * T) = U2 T := by
    exact hU
  have hV : Nat.floor (T / 3) = V2 T := by
    dsimp [V2]
  have hVc : Nat.floor (T / 3) = V2 T := by
    exact hV
  rw [hαθ] at ⊢
  rw [← hT3] at ⊢
  rw [hT3c] at ⊢
  rw [hUc] at ⊢
  rw [hVc] at ⊢
  rw [hbridge] at ⊢
  change ‖TernaryGoldbach.MinorArcs.typeII θ (T ^ 3) (U2 T) (V2 T)‖ ≤
    1.413 * (Real.log T * √(Real.log T)) * (T ^ 2 * √T)
  exact hI

end TernaryGoldbach.SecondBook


