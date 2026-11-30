-- Prove2me | solution 1 for Auto.endpointEnergy_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:11:53.317137+00:00
-- url     : https://prove2.me/submissions/f99be508-3ca7-4c6c-904e-9c7f5504efd3

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_a3.hex_d5.Thm_Auto_endpointEnergy_smul_tuple
public import Theorems.hex_62.hex_ed.Thm_Auto_eLpNorm_normalize
public import Theorems.hex_0b.hex_be.Thm_Auto_schwartz_eq_zero_of_eLpNorm_eq_zero
public import Theorems.hex_58.hex_52.Thm_Auto_endpointEnergy_eq_zero_of_component_eq_zero
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (p : Fin n → ℝ≥0∞)
    (hp : ∀ i, p i ≠ 0) (J : ℕ) (t : Fin (J + 1) → ℝ) (χ : ℝ → ℝ)
    (B : ℝ≥0∞)
    (hendpoint : ∀ g : Fin n → SchwartzMap (rteRealVector n) ℝ,
      (∀ i, eLpNorm (g i) (p i) volume = 1) →
      endpointEnergy J t χ (fun i x ↦ g i x) ≤ B)
    (f : Fin n → SchwartzMap (rteRealVector n) ℝ) :
    endpointEnergy J t χ (fun i x ↦ f i x) ≤
      B * ∏ i, eLpNorm (f i) (p i) volume ^ 2 := by
  let q : Fin n → ℝ≥0∞ := fun i ↦ eLpNorm (f i) (p i) volume
  have hqtop : ∀ i, q i ≠ ∞ := by
    intro i
    apply MemLp.eLpNorm_ne_top
    exact SchwartzMap.memLp (f i) (p i)
  by_cases hq : ∀ i, q i ≠ 0
  · let a : Fin n → ℝ := fun i ↦ (q i).toReal
    let g : Fin n → SchwartzMap (rteRealVector n) ℝ := fun i ↦ (a i)⁻¹ • f i
    have hapos : ∀ i, 0 < a i := fun i ↦ ENNReal.toReal_pos (hq i) (hqtop i)
    have hgnorm : ∀ i, eLpNorm (g i) (p i) volume = 1 := by
      intro i
      change eLpNorm ((q i).toReal⁻¹ • (f i : rteRealVector n → ℝ)) (p i) volume = 1
      exact eLpNorm_normalize (p i) volume (f i) (hq i) (hqtop i)
    have hfg : (fun i x ↦ f i x) = (fun i x ↦ a i * g i x) := by
      funext i x
      dsimp [g]
      change f i x = a i * ((a i)⁻¹ * f i x)
      rw [← mul_assoc, mul_inv_cancel₀ (hapos i).ne', one_mul]
    have hscale : ‖∏ i, a i‖ₑ = ∏ i, q i := by
      rw [Real.enorm_eq_ofReal]
      · rw [ENNReal.ofReal_prod_of_nonneg]
        · apply Finset.prod_congr rfl
          intro i _
          exact ENNReal.ofReal_toReal (hqtop i)
        · intro i _
          exact (hapos i).le
      · exact Finset.prod_nonneg fun i _ ↦ (hapos i).le
    calc
      endpointEnergy J t χ (fun i x ↦ f i x) =
          endpointEnergy J t χ (fun i x ↦ a i * g i x) := by rw [hfg]
      _ = ‖∏ i, a i‖ₑ ^ 2 * endpointEnergy J t χ (fun i x ↦ g i x) :=
        endpointEnergy_smul_tuple J t χ a (fun i x ↦ g i x)
      _ ≤ ‖∏ i, a i‖ₑ ^ 2 * B := by
        gcongr
        exact hendpoint g hgnorm
      _ = B * ∏ i, eLpNorm (f i) (p i) volume ^ 2 := by
        rw [hscale]
        change (∏ i, q i) ^ 2 * B = B * ∏ i, q i ^ 2
        rw [Finset.prod_pow]
        ac_rfl
  · have hq' : ∃ i, q i = 0 := by
      by_contra hq'
      apply hq
      intro i hqi
      exact hq' ⟨i, hqi⟩
    obtain ⟨i, hqi⟩ := hq'
    have hfi : f i = 0 :=
      schwartz_eq_zero_of_eLpNorm_eq_zero (f i) (p i) (hp i) hqi
    rw [endpointEnergy_eq_zero_of_component_eq_zero J t χ (fun i x ↦ f i x) i]
    · exact bot_le
    · simpa using congrArg (fun g : SchwartzMap (rteRealVector n) ℝ ↦
        (g : rteRealVector n → ℝ)) hfi
end Auto
