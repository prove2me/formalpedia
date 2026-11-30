-- Prove2me | solution 1 for PriceCapacities.LowerBound.proposition_B_1
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T17:00:49.107035+00:00
-- url     : https://prove2.me/submissions/caa74508-4e21-45ed-aae6-a626ca791c1b

import Definitions.hex_9e.hex_06.Def_PriceCapacities_LowerBound_Fourier
noncomputable section
namespace WalshHelpers
namespace CapacitatedCoresets
abbrev PatternIndex (r : ℕ) := Fin r → Bool
def walshBit (s x : Bool) : ℝ := if s && x then -1 else 1

def walshCharacter {r : ℕ} (s x : PatternIndex r) : ℝ := ∏ i, walshBit (s i) (x i)

theorem walshBit_orthogonality (s t : Bool) :
    (∑ b : Bool, walshBit s b * walshBit t b) = if s = t then 2 else 0 := by
  cases s <;> cases t <;> norm_num [walshBit, Fintype.sum_bool]

theorem walshCharacter_comm {r : ℕ} (s x : PatternIndex r) :
    walshCharacter s x = walshCharacter x s := by
  simp only [walshCharacter, walshBit, Bool.and_comm]

theorem walsh_orthogonality {r : ℕ} (s t : PatternIndex r) :
    (∑ x : PatternIndex r, walshCharacter s x * walshCharacter t x) =
      if s = t then (2 : ℝ) ^ r else 0 := by
  calc
    (∑ x : PatternIndex r, walshCharacter s x * walshCharacter t x) =
        ∑ x : PatternIndex r, ∏ i, (walshBit (s i) (x i) * walshBit (t i) (x i)) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin r, ∑ b : Bool, walshBit (s i) b * walshBit (t i) b :=
      (Fintype.prod_sum (fun i b => walshBit (s i) b * walshBit (t i) b)).symm
    _ = ∏ i : Fin r, if s i = t i then (2 : ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro i hi
      exact walshBit_orthogonality _ _
    _ = if s = t then (2 : ℝ) ^ r else 0 := by
      by_cases hst : s = t
      · subst t
        simp
      · have hcoord : ∃ i, s i ≠ t i := by
          by_contra hn
          apply hst
          funext i
          by_contra hi
          exact hn ⟨i, hi⟩
        obtain ⟨i, hi⟩ := hcoord
        rw [if_neg hst]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem walsh_dual_orthogonality {r : ℕ} (x y : PatternIndex r) :
    (∑ s : PatternIndex r, walshCharacter s x * walshCharacter s y) =
      if x = y then (2 : ℝ) ^ r else 0 := by
  simpa only [walshCharacter_comm] using walsh_orthogonality x y

theorem walsh_inversion {r : ℕ} (f : PatternIndex r → ℝ) (x : PatternIndex r) :
    (1 / (2 : ℝ) ^ r) * (∑ s : PatternIndex r,
      (∑ y : PatternIndex r, f y * walshCharacter s y) * walshCharacter s x) = f x := by
  have hsum : (∑ s : PatternIndex r,
      (∑ y : PatternIndex r, f y * walshCharacter s y) * walshCharacter s x) =
      f x * (2 : ℝ) ^ r := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      (∑ y : PatternIndex r, ∑ s : PatternIndex r,
          (f y * walshCharacter s y) * walshCharacter s x) =
          ∑ y : PatternIndex r, f y * (∑ s : PatternIndex r, walshCharacter s y * walshCharacter s x) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        ring
      _ = ∑ y : PatternIndex r, f y * (if y = x then (2 : ℝ) ^ r else 0) := by
        simp_rw [walsh_dual_orthogonality]
      _ = _ := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y hy hyx
          rw [if_neg hyx, mul_zero]
        · intro hx
          exact False.elim (hx (Finset.mem_univ x))
  rw [hsum]
  field_simp


end CapacitatedCoresets
end WalshHelpers
open WalshHelpers
open scoped BigOperators
open PriceCapacities.LowerBound
noncomputable section
namespace CubeFourierProof
variable {d : ℕ}

private def signAt (b : Bool) : ℤˣ := if b then -1 else 1

private def cubeEquiv (d : ℕ) : (Fin d → Bool) ≃ Cube d where
  toFun x := fun i => signAt (x i)
  invFun y := fun i => decide (y i = -1)
  left_inv x := by funext i; cases h : x i <;> simp [signAt,h]
  right_inv y := by
    funext i
    rcases Int.units_eq_one_or (y i) with h | h <;> simp [signAt,h]

private def bits (S : Finset (Fin d)) : Fin d → Bool := fun i => decide (i ∈ S)

private def subEquiv (d : ℕ) : Finset (Fin d) ≃ (Fin d → Bool) where
  toFun := bits
  invFun s := Finset.univ.filter (fun i => s i = true)
  left_inv S := by ext; simp [bits]
  right_inv s := by funext j; cases h : s j <;> simp [bits,h]

open CapacitatedCoresets

private theorem character (S : Finset (Fin d)) (x : Fin d → Bool) :
    parity S (cubeEquiv d x) = walshCharacter (bits S) x := by
  classical
  unfold walshCharacter
  calc
    _ = ∏ i ∈ S, walshBit (bits S i) (x i) := by
      apply Finset.prod_congr rfl
      intro i hi
      cases h : x i <;> simp [cubeEquiv,signAt,bits,hi,h,walshBit,sgn]
    _ = _ := Finset.prod_subset (Finset.subset_univ S) (by
      intro i _ hi
      simp [bits,hi,walshBit])

private theorem orth (S T : Finset (Fin d)) :
    cubeInner (parity S) (parity T) = if S = T then 1 else 0 := by
  classical
  unfold cubeInner
  rw [← (cubeEquiv d).sum_comp]
  simp only [character, walsh_orthogonality]
  have he : bits S = bits T ↔ S = T := (subEquiv d).injective.eq_iff
  by_cases h : S = T <;> simp [he,h]

private theorem recon (g : Cube d → ℝ) (y : Cube d) :
    g y = ∑ S : Finset (Fin d), PriceCapacities.LowerBound.fourierCoeff g S * parity S y := by
  classical
  obtain ⟨x,rfl⟩ := (cubeEquiv d).surjective y
  unfold PriceCapacities.LowerBound.fourierCoeff cubeInner
  simp_rw [← (cubeEquiv d).sum_comp (fun v => g v * _),character,mul_assoc]
  rw [← Finset.mul_sum]
  have h := walsh_inversion (fun y => g (cubeEquiv d y)) x
  rw [← (subEquiv d).sum_comp] at h
  have hbits (S : Finset (Fin d)) : (subEquiv d) S = bits S := rfl
  simp only [one_div,hbits] at h
  convert h.symm using 1

private theorem extract (c : Finset (Fin d) → ℝ) (T : Finset (Fin d)) :
    PriceCapacities.LowerBound.fourierCoeff (fun y => ∑ S : Finset (Fin d), c S * parity S y) T = c T := by
  classical
  unfold PriceCapacities.LowerBound.fourierCoeff cubeInner
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  calc
    _ = ∑ S : Finset (Fin d), c S * cubeInner (parity S) (parity T) := by
      apply Finset.sum_congr rfl
      intro S _
      unfold cubeInner
      simp_rw [mul_assoc,← Finset.mul_sum]
      ring
    _ = _ := by simp [orth]

private theorem energy (g : Cube d → ℝ) :
    cubeNorm g ^ 2 = ∑ S : Finset (Fin d), PriceCapacities.LowerBound.fourierCoeff g S ^ 2 := by
  classical
  have hnon : 0 ≤ cubeInner g g := by
    unfold cubeInner
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun y _ => mul_self_nonneg _))
  rw [cubeNorm,Real.sq_sqrt hnon]
  unfold cubeInner
  calc
    _ = ((2 : ℝ) ^ d)⁻¹ * ∑ y, (∑ S : Finset (Fin d), PriceCapacities.LowerBound.fourierCoeff g S * parity S y) * g y := by
      simp_rw [← recon]
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      simp_rw [mul_assoc,← Finset.mul_sum]
      unfold PriceCapacities.LowerBound.fourierCoeff cubeInner
      simp_rw [mul_comm (parity S _) (g _)]
      ring

end CubeFourierProof

open CubeFourierProof
theorem solution (d : ℕ) :
    (∀ S T : Finset (Fin d), cubeInner (parity S) (parity T) = if S = T then 1 else 0) ∧
    ∀ g : Cube d → ℝ,
      (∀ y, g y = ∑ S : Finset (Fin d), PriceCapacities.LowerBound.fourierCoeff g S * parity S y) ∧
      (∀ c : Finset (Fin d) → ℝ, (∀ y, g y = ∑ S : Finset (Fin d), c S * parity S y) →
        c = PriceCapacities.LowerBound.fourierCoeff g) ∧
      cubeNorm g ^ 2 = ∑ S : Finset (Fin d), PriceCapacities.LowerBound.fourierCoeff g S ^ 2 := by
  classical
  refine ⟨orth, fun g => ⟨recon g, ?_, energy g⟩⟩
  intro c hc
  funext S
  have he : g = fun y => ∑ T : Finset (Fin d), c T * parity T y := funext hc
  rw [he,extract]
