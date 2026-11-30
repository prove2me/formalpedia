-- Prove2me | solution 1 for Auto.aux_rv_complexEndpointEnergy_complexification_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:20:07.57568+00:00
-- url     : https://prove2.me/submissions/d5d55936-9583-46b3-94a5-c0e545cda2a5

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
public import Theorems.hex_93.hex_c8.Thm_Auto_aux_rv_complexEndpointEnergy_complexification_le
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
theorem _root_.solution {n J : ℕ}
    (t : Fin (J + 1) → ℝ) (χ : ℝ → ℝ) (f : Fin n → rteRealVector n → ℂ)
    (B : ℝ≥0∞)
    (hint : ∀ ε : Fin n → Fin 2, ∀ j : Fin J, ∀ x : rteRealVector n, ∀ r : Fin 2,
      Integrable (fun s : ℝ ↦
        (scaleKernel (if r = 0 then t j.succ else t j.castSucc) χ s : ℂ) * ∏ i,
          (complexComponent ε f i (x + s • coordinateAxis i) : ℂ)))
    (hmem : ∀ ε : Fin n → Fin 2, ∀ j : Fin J,
      MemLp (fun x ↦ Auto.rteTwistedAverageAtScale (t j.succ) χ
          (complexComponent ε f) x -
        Auto.rteTwistedAverageAtScale (t j.castSucc) χ
          (complexComponent ε f) x) 2 volume)
    (hreal : ∀ ε : Fin n → Fin 2,
      endpointEnergy J t χ (complexComponent ε f) ≤ B) :
    complexEndpointEnergy J t χ f ≤ (2 : ℝ≥0∞) ^ (2 * n) * B := by
  let K : ℝ≥0∞ := Fintype.card (Fin n → Fin 2)
  calc
    complexEndpointEnergy J t χ f ≤ K *
        ∑ ε : Fin n → Fin 2, endpointEnergy J t χ (complexComponent ε f) := by
      exact aux_rv_complexEndpointEnergy_complexification_le t χ f hint hmem
    _ ≤ K * ∑ _ε : Fin n → Fin 2, B := by
      gcongr with ε
      exact hreal ε
    _ = K * (K * B) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    _ = (2 : ℝ≥0∞) ^ (2 * n) * B := by
      have hK : K = (2 : ℝ≥0∞) ^ n := by
        simp [K]
      rw [hK, ← mul_assoc, ← pow_add]
      congr 2
      omega
end Auto
