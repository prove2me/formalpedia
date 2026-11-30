-- Prove2me | solution 1 for Auto.aux_target_packed_core_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:20:24.914041+00:00
-- url     : https://prove2.me/submissions/80ca197d-85b1-4445-95b1-4d96b301d8bb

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
public import Theorems.hex_b2.hex_0b.Thm_Auto_RawStability_aux_eLpNorm_sq_endpointLpCMLM_eq_complexEndpointEnergy
public import Theorems.hex_f6.hex_06.Thm_Auto_RawStability_aux_complexEndpointEnergy_congr_ae
public import Theorems.hex_90.hex_24.Thm_Auto_aux_ContinuousMultilinearMap_norm_sq_le_of_denseRange_functions
public import Theorems.hex_11.hex_ef.Thm_Auto_aux_denseRange_integrableSimpleFuncToLp
public import Theorems.hex_d7.hex_ba.Thm_Auto_aux_enorm_sq_le_of_norm_sq_le
public import Theorems.hex_ba.hex_76.Thm_Auto_aux_norm_sq_le_of_enorm_sq_le


set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {n J : ℕ} (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (D : ℝ) (hD : 0 ≤ D)
    (hcore : ∀ x : ∀ _i,
      Auto.aux_integrableSimpleFuncSubmodule
        (volume : Measure (rteRealVector n)),
      ‖RawStability.aux_endpointLpCMLM p hp_top hsum t htpos
          (fun i ↦ Auto.aux_integrableSimpleFuncToLp
            (p i) volume (hp_top i) (x i))‖ₑ ^ 2 ≤
        ENNReal.ofReal D * ∏ i,
          ‖Auto.aux_integrableSimpleFuncToLp
            (p i) volume (hp_top i) (x i)‖ₑ ^ 2)
    (f : Fin n → rteRealVector n → ℂ) (hf : ∀ i, MemLp (f i) (p i) volume) :
    complexEndpointEnergy J t unitIntervalKernel f ≤
      ENNReal.ofReal D * ∏ i, eLpNorm (f i) (p i) volume ^ 2 := by
  let B := RawStability.aux_endpointLpCMLM p hp_top hsum t htpos
  let e : ∀ i,
      Auto.aux_integrableSimpleFuncSubmodule
        (volume : Measure (rteRealVector n)) → Lp ℂ (p i) volume :=
    fun i ↦ Auto.aux_integrableSimpleFuncToLp
      (p i) volume (hp_top i)
  have hdense : ∀ i, DenseRange (e i) := by
    intro i
    exact Auto.aux_denseRange_integrableSimpleFuncToLp
      (p i) volume (hp_top i)
  have hbound : ∀ x : ∀ i, Lp ℂ (p i) volume,
      ‖B x‖ ^ 2 ≤ D * ∏ i, ‖x i‖ ^ 2 := by
    apply
      Auto.aux_ContinuousMultilinearMap_norm_sq_le_of_denseRange_functions
      (B := B) (e := e) hdense D
    intro x
    exact Auto.aux_norm_sq_le_of_enorm_sq_le
      D hD (B (fun i ↦ e i (x i))) (fun i ↦ e i (x i)) (hcore x)
  let fp : ∀ i, Lp ℂ (p i) volume := fun i ↦ (hf i).toLp (f i)
  have hfp (i : Fin n) : (fp i : rteRealVector n → ℂ) =ᵐ[volume] f i := by
    exact MemLp.coeFn_toLp (hf i)
  have hinput (i : Fin n) : ‖fp i‖ₑ = eLpNorm (f i) (p i) volume := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (hfp i)
  have hbound' : ‖B fp‖ₑ ^ 2 ≤ ENNReal.ofReal D * ∏ i, ‖fp i‖ₑ ^ 2 :=
    Auto.aux_enorm_sq_le_of_norm_sq_le
      D hD (B fp) fp (hbound fp)
  calc
    complexEndpointEnergy J t unitIntervalKernel f =
        complexEndpointEnergy J t unitIntervalKernel (fun i x ↦ fp i x) :=
      RawStability.aux_complexEndpointEnergy_congr_ae t htpos f (fun i x ↦ fp i x)
        (fun i ↦ (hfp i).symm)
    _ = eLpNorm ((B fp : Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
        (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) 2
          ((Measure.count : Measure (Fin J)).prod volume) ^ 2 := by
      exact (RawStability.aux_eLpNorm_sq_endpointLpCMLM_eq_complexEndpointEnergy
        p hp_top hsum t htpos fp).symm
    _ = ‖B fp‖ₑ ^ 2 := by
      rw [Lp.enorm_def]
    _ ≤ ENNReal.ofReal D * ∏ i, ‖fp i‖ₑ ^ 2 := hbound'
    _ = ENNReal.ofReal D * ∏ i, eLpNorm (f i) (p i) volume ^ 2 := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [hinput i]
end Auto
