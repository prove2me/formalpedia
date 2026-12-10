-- Prove2me | solution 1 for GlobalTheory.Poinc.exists_vecMul_eq_nat_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:14:53.4374+00:00
-- url     : https://prove2.me/submissions/6b84c340-8943-4706-8418-ab33c0973cd2

import Mathlib
import Definitions.hex_8e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmBilinFormEqZeroOfWeightedQuadraticSumLiftsStatement
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormBilinFormsEqSumMinimiserValues
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open Matrix
open GlobalTheory GlobalTheory.Poinc
theorem solution {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (A : Matrix ι I ℤ) (hA : ∀ x, A *ᵥ x = 0 → x = 0) (w : I → ℤ) :
    ∃ D : ℕ, 0 < D ∧ ∃ ν : ι → ℤ, ν ᵥ* A = (D : ℤ) • w := by
  classical
  set Aq : Matrix ι I ℚ := A.map (Int.cast : ℤ → ℚ) with hAq
  have hinj : Function.Injective Aq.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : Aq *ᵥ x = 0 := hx
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
    choose z hz using hb
    have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
    have hzero : A *ᵥ z = 0 := by
      ext c
      have h1 : (Aq *ᵥ x) c = 0 := by rw [hx']; rfl
      have h2 : (((A *ᵥ z) c : ℤ) : ℚ) = (b : ℚ) * (Aq *ᵥ x) c := by
        simp only [mulVec, dotProduct, hAq, Matrix.map_apply, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hz i
        simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at this
        rw [this]; ring
      rw [h1, mul_zero] at h2
      exact_mod_cast h2
    have hz0 := hA z hzero
    funext i
    have := hz i
    rw [hz0] at this
    simp only [Pi.zero_apply, algebraMap_int_eq, eq_intCast, Int.cast_zero, zsmul_eq_mul] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd (by exact_mod_cast h) hb0
    · exact h
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective Aq.mulVecLin (LinearMap.ker_eq_bot.mpr hinj)
  let wq : I → ℚ := fun i => (w i : ℚ)
  let φ : (ι → ℚ) →ₗ[ℚ] ℚ := ∑ i, wq i • ((LinearMap.proj i : (I → ℚ) →ₗ[ℚ] ℚ).comp L)
  have hφ : ∀ y, φ y = ∑ i, wq i * L y i := by
    intro y; simp [φ, LinearMap.sum_apply]
  let νq : ι → ℚ := fun c => φ (Pi.single c 1)
  have hφsum : ∀ y, φ y = ∑ c, y c * νq c := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ y]
    simp only [map_sum, map_smul, smul_eq_mul, νq]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  have hνq : ∀ i, ∑ c, νq c * Aq c i = wq i := by
    intro i
    have h1 : Aq.mulVecLin (Pi.single i 1) = fun c => Aq c i := by
      ext c; simp [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    have h2 : L (fun c => Aq c i) = Pi.single i 1 := by
      rw [← h1]; exact LinearMap.congr_fun hL _
    have h3 := hφsum (fun c => Aq c i)
    rw [hφ, h2] at h3
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
    rw [h3]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  obtain ⟨b', hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) νq
  choose z hz using hb
  obtain ⟨b, hb0⟩ : ∃ b : ℤ, b ≠ 0 ∧ ∀ c, (b : ℚ) * νq c = z c := by
    refine ⟨(b' : ℤ), nonZeroDivisors.coe_ne_zero b', fun c => ?_⟩
    have := hz c
    simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at this
    exact this.symm
  obtain ⟨hb0, hz'⟩ := hb0
  refine ⟨b.natAbs, Int.natAbs_pos.mpr hb0, fun c => b.sign * z c, ?_⟩
  funext i
  have hq : ((b.sign * b : ℤ) : ℚ) = (b.natAbs : ℚ) := by
    rw [Int.sign_mul_self_eq_natAbs] ; simp
  have key : (((∑ c, (b.sign * z c) * A c i : ℤ)) : ℚ) = ((b.natAbs : ℤ) * w i : ℤ) := by
    push_cast
    have : ∀ c, ((b.sign : ℚ) * (z c : ℚ)) * (A c i : ℚ) = (b.sign * b : ℤ) * (νq c * Aq c i) := by
      intro c
      rw [← hz' c]; push_cast; simp only [hAq, Matrix.map_apply]; ring
    simp only [this, ← Finset.mul_sum, hνq, hq]
    simp [wq]
  have := Int.cast_injective (α := ℚ) key
  simpa [Matrix.vecMul, dotProduct] using this
