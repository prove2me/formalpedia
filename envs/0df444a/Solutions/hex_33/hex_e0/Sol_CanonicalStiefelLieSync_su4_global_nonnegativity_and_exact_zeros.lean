-- Prove2me | solution 1 for CanonicalStiefelLieSync.su4_global_nonnegativity_and_exact_zeros
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:24:25.10792+00:00
-- url     : https://prove2.me/submissions/a969e775-4984-4ab9-8bca-fcf0b936cb14

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_44.hex_76.Thm_CanonicalStiefelLieSync_int_mul_eq_zero_iff
import Theorems.hex_ad.hex_7a.Thm_CanonicalStiefelLieSync_int_sq_nonneg

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (x y z M : Int)
    (hM : 0 < M) (hx : x * x ≤ M * M) (hy : y * y ≤ M * M) (hz : z * z ≤ M * M) :
    let val :=
      5 * (((M * M * x - M * (y * z)) * (M * M * x - M * (y * z))
          + (M * M * y - M * (z * x)) * (M * M * y - M * (z * x)))
          + (M * M * z - M * (x * y)) * (M * M * z - M * (x * y)))
      + 7 * ((x * x * ((M * M - y * y) * (M * M - z * z))
            + y * y * ((M * M - z * z) * (M * M - x * x)))
            + z * z * ((M * M - x * x) * (M * M - y * y)))
      + ((x * x * (y * y) * (M * M - z * z)
        + y * y * (z * z) * (M * M - x * x))
        + z * z * (x * x) * (M * M - y * y))
    0 ≤ val ∧
    (val = 0 ↔ ((x = 0 ∧ y = 0 ∧ z = 0) ∨
                (x * x = M * M ∧ y * y = M * M ∧ z * z = M * M ∧ x * y * z = M * M * M))) := by
  have hx2 : 0 ≤ x * x := int_sq_nonneg x
  have hy2 : 0 ≤ y * y := int_sq_nonneg y
  have hz2 : 0 ≤ z * z := int_sq_nonneg z
  have hdx : 0 ≤ M * M - x * x := by omega
  have hdy : 0 ≤ M * M - y * y := by omega
  have hdz : 0 ≤ M * M - z * z := by omega
  have ha1 : 0 ≤ (M * M * x - M * (y * z)) * (M * M * x - M * (y * z)) := int_sq_nonneg _
  have ha2 : 0 ≤ (M * M * y - M * (z * x)) * (M * M * y - M * (z * x)) := int_sq_nonneg _
  have ha3 : 0 ≤ (M * M * z - M * (x * y)) * (M * M * z - M * (x * y)) := int_sq_nonneg _
  have hb1 : 0 ≤ x * x * ((M * M - y * y) * (M * M - z * z)) := Int.mul_nonneg hx2 (Int.mul_nonneg hdy hdz)
  have hb2 : 0 ≤ y * y * ((M * M - z * z) * (M * M - x * x)) := Int.mul_nonneg hy2 (Int.mul_nonneg hdz hdx)
  have hb3 : 0 ≤ z * z * ((M * M - x * x) * (M * M - y * y)) := Int.mul_nonneg hz2 (Int.mul_nonneg hdx hdy)
  have hc1 : 0 ≤ x * x * (y * y) * (M * M - z * z) := Int.mul_nonneg (Int.mul_nonneg hx2 hy2) hdz
  have hc2 : 0 ≤ y * y * (z * z) * (M * M - x * x) := Int.mul_nonneg (Int.mul_nonneg hy2 hz2) hdx
  have hc3 : 0 ≤ z * z * (x * x) * (M * M - y * y) := Int.mul_nonneg (Int.mul_nonneg hz2 hx2) hdy
  dsimp only
  constructor
  · omega
  · constructor
    · intro hval
      have eA1 : (M * M * x - M * (y * z)) * (M * M * x - M * (y * z)) = 0 := by omega
      have eA2 : (M * M * y - M * (z * x)) * (M * M * y - M * (z * x)) = 0 := by omega
      have eA3 : (M * M * z - M * (x * y)) * (M * M * z - M * (x * y)) = 0 := by omega
      have eB1 : x * x * ((M * M - y * y) * (M * M - z * z)) = 0 := by omega
      have eB2 : y * y * ((M * M - z * z) * (M * M - x * x)) = 0 := by omega
      have eB3 : z * z * ((M * M - x * x) * (M * M - y * y)) = 0 := by omega
      have eC1 : x * x * (y * y) * (M * M - z * z) = 0 := by omega
      have eC2 : y * y * (z * z) * (M * M - x * x) = 0 := by omega
      have eC3 : z * z * (x * x) * (M * M - y * y) = 0 := by omega
      have hA1 : M * M * x = M * (y * z) := by
        cases int_mul_eq_zero_iff _ _ eA1 <;> omega
      have hA2 : M * M * y = M * (z * x) := by
        cases int_mul_eq_zero_iff _ _ eA2 <;> omega
      have hA3 : M * M * z = M * (x * y) := by
        cases int_mul_eq_zero_iff _ _ eA3 <;> omega
      have hMne : M ≠ 0 := by omega
      have hxy : M * x = y * z := by
        have h : M * (M * x - y * z) = 0 := by rw [Int.mul_sub, ← Int.mul_assoc]; omega
        cases int_mul_eq_zero_iff _ _ h with | inl h0 => exact absurd h0 hMne | inr h0 => omega
      have hyz : M * y = z * x := by
        have h : M * (M * y - z * x) = 0 := by rw [Int.mul_sub, ← Int.mul_assoc]; omega
        cases int_mul_eq_zero_iff _ _ h with | inl h0 => exact absurd h0 hMne | inr h0 => omega
      have hzx : M * z = x * y := by
        have h : M * (M * z - x * y) = 0 := by rw [Int.mul_sub, ← Int.mul_assoc]; omega
        cases int_mul_eq_zero_iff _ _ h with | inl h0 => exact absurd h0 hMne | inr h0 => omega
      cases int_mul_eq_zero_iff (x * x) ((M * M - y * y) * (M * M - z * z)) eB1 with
      | inl hx0 =>
        have ex0 : x = 0 := by cases int_mul_eq_zero_iff x x hx0 <;> assumption
        have ey0 : y = 0 := by
          rw [ex0, Int.mul_zero] at hyz
          cases int_mul_eq_zero_iff M y hyz with | inl hm => exact absurd hm hMne | inr h => exact h
        have ez0 : z = 0 := by
          rw [ex0, Int.zero_mul] at hzx
          cases int_mul_eq_zero_iff M z hzx with | inl hm => exact absurd hm hMne | inr h => exact h
        exact Or.inl ⟨ex0, ey0, ez0⟩
      | inr hyzM =>
        -- At least one of y^2 = M^2 or z^2 = M^2 holds, and x != 0 (if x=0 we'd be in inl)
        cases Decidable.em (x = 0) with
        | inl ex0 =>
          have ey0 : y = 0 := by
            rw [ex0, Int.mul_zero] at hyz
            cases int_mul_eq_zero_iff M y hyz with | inl hm => exact absurd hm hMne | inr h => exact h
          have ez0 : z = 0 := by
            rw [ex0, Int.zero_mul] at hzx
            cases int_mul_eq_zero_iff M z hzx with | inl hm => exact absurd hm hMne | inr h => exact h
          exact Or.inl ⟨ex0, ey0, ez0⟩
        | inr hxne =>
          have hx2ne : x * x ≠ 0 := fun h => hxne (by cases int_mul_eq_zero_iff x x h <;> assumption)
          -- From hyzM: y^2 = M^2 or z^2 = M^2
          cases int_mul_eq_zero_iff (M * M - y * y) (M * M - z * z) hyzM with
          | inl hyM =>
            have eyM : y * y = M * M := by omega
            have hy2ne : y * y ≠ 0 := by
              rw [eyM]; exact fun h => hMne (by cases int_mul_eq_zero_iff M M h <;> assumption)
            have ezM : z * z = M * M := by
              cases int_mul_eq_zero_iff (x * x * (y * y)) (M * M - z * z) eC1 with
              | inl hxy0 =>
                cases int_mul_eq_zero_iff (x * x) (y * y) hxy0 with
                | inl h => exact absurd h hx2ne
                | inr h => exact absurd h hy2ne
              | inr h => omega
            have hz2ne : z * z ≠ 0 := by
              rw [ezM]; exact fun h => hMne (by cases int_mul_eq_zero_iff M M h <;> assumption)
            have exM : x * x = M * M := by
              cases int_mul_eq_zero_iff (y * y * (z * z)) (M * M - x * x) eC2 with
              | inl hyz0 =>
                cases int_mul_eq_zero_iff (y * y) (z * z) hyz0 with
                | inl h => exact absurd h hy2ne
                | inr h => exact absurd h hz2ne
              | inr h => omega
            have hxyz : x * y * z = M * M * M := by
              have h1 : x * (M * x) = x * (y * z) := congrArg (x * ·) hxy
              have h2 : x * (M * x) = M * (x * x) := by rw [← Int.mul_assoc, Int.mul_comm x M, Int.mul_assoc]
              rw [h2, exM] at h1
              rw [Int.mul_assoc x y z, ← h1, ← Int.mul_assoc]
            exact Or.inr ⟨exM, eyM, ezM, hxyz⟩
          | inr hzM =>
            have ezM : z * z = M * M := by omega
            have hz2ne : z * z ≠ 0 := by
              rw [ezM]; exact fun h => hMne (by cases int_mul_eq_zero_iff M M h <;> assumption)
            have eyM : y * y = M * M := by
              cases int_mul_eq_zero_iff (z * z * (x * x)) (M * M - y * y) eC3 with
              | inl hzx0 =>
                cases int_mul_eq_zero_iff (z * z) (x * x) hzx0 with
                | inl h => exact absurd h hz2ne
                | inr h => exact absurd h hx2ne
              | inr h => omega
            have hy2ne : y * y ≠ 0 := by
              rw [eyM]; exact fun h => hMne (by cases int_mul_eq_zero_iff M M h <;> assumption)
            have exM : x * x = M * M := by
              cases int_mul_eq_zero_iff (y * y * (z * z)) (M * M - x * x) eC2 with
              | inl hyz0 =>
                cases int_mul_eq_zero_iff (y * y) (z * z) hyz0 with
                | inl h => exact absurd h hy2ne
                | inr h => exact absurd h hz2ne
              | inr h => omega
            have hxyz : x * y * z = M * M * M := by
              have h1 : x * (M * x) = x * (y * z) := congrArg (x * ·) hxy
              have h2 : x * (M * x) = M * (x * x) := by rw [← Int.mul_assoc, Int.mul_comm x M, Int.mul_assoc]
              rw [h2, exM] at h1
              rw [Int.mul_assoc x y z, ← h1, ← Int.mul_assoc]
            exact Or.inr ⟨exM, eyM, ezM, hxyz⟩
    · intro hor
      cases hor with
      | inl h0 =>
        rcases h0 with ⟨rfl, rfl, rfl⟩
        simp
      | inr h1 =>
        rcases h1 with ⟨exM, eyM, ezM, hxyz⟩
        have hMne : M ≠ 0 := by omega
        have hxne : x ≠ 0 := fun h => hMne (by rw [h] at exM; cases int_mul_eq_zero_iff M M exM.symm <;> assumption)
        have hyne : y ≠ 0 := fun h => hMne (by rw [h] at eyM; cases int_mul_eq_zero_iff M M eyM.symm <;> assumption)
        have hzne : z ≠ 0 := fun h => hMne (by rw [h] at ezM; cases int_mul_eq_zero_iff M M ezM.symm <;> assumption)
        have hA1 : M * M * x - M * (y * z) = 0 := by
          have h : x * (M * M * x - M * (y * z)) = 0 := by
            rw [Int.mul_sub]
            have t1 : x * (M * M * x) = (x * x) * (M * M) := by
              rw [Int.mul_comm (M * M) x, ← Int.mul_assoc]
            have t2 : x * (M * (y * z)) = M * (x * y * z) := by
              rw [← Int.mul_assoc, Int.mul_comm x M, Int.mul_assoc, Int.mul_assoc]
            rw [t1, t2, exM, hxyz]
            have t3 : M * M * (M * M) = M * (M * M * M) := by
              rw [Int.mul_assoc, ← Int.mul_assoc M M M]
            rw [t3]; exact Int.sub_self _
          cases int_mul_eq_zero_iff _ _ h with | inl h0 => exact absurd h0 hxne | inr h0 => exact h0
        have hA2 : M * M * y - M * (z * x) = 0 := by
          have h : y * (M * M * y - M * (z * x)) = 0 := by
            rw [Int.mul_sub]
            have t1 : y * (M * M * y) = (y * y) * (M * M) := by
              rw [Int.mul_comm (M * M) y, ← Int.mul_assoc]
            have t2 : y * (M * (z * x)) = M * (x * y * z) := by
              rw [← Int.mul_assoc, Int.mul_comm y M, Int.mul_assoc, Int.mul_comm z x, ← Int.mul_assoc y x z, Int.mul_comm y x]
            rw [t1, t2, eyM, hxyz]
            have t3 : M * M * (M * M) = M * (M * M * M) := by
              rw [Int.mul_assoc, ← Int.mul_assoc M M M]
            rw [t3]; exact Int.sub_self _
          cases int_mul_eq_zero_iff _ _ h with | inl h0 => exact absurd h0 hyne | inr h0 => exact h0
        have hA3 : M * M * z - M * (x * y) = 0 := by
          have h : z * (M * M * z - M * (x * y)) = 0 := by
            rw [Int.mul_sub]
            have t1 : z * (M * M * z) = (z * z) * (M * M) := by
              rw [Int.mul_comm (M * M) z, ← Int.mul_assoc]
            have t2 : z * (M * (x * y)) = M * (x * y * z) := by
              rw [← Int.mul_assoc, Int.mul_comm z M, Int.mul_assoc, Int.mul_comm z (x * y)]
            rw [t1, t2, ezM, hxyz]
            have t3 : M * M * (M * M) = M * (M * M * M) := by
              rw [Int.mul_assoc, ← Int.mul_assoc M M M]
            rw [t3]; exact Int.sub_self _
          cases int_mul_eq_zero_iff _ _ h with | inl h0 => exact absurd h0 hzne | inr h0 => exact h0
        rw [hA1, hA2, hA3, exM, eyM, ezM]
        simp
