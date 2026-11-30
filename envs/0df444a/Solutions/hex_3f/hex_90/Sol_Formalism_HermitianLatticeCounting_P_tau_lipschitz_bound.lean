-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.P.tau_lipschitz_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:14:10.587577+00:00
-- url     : https://prove2.me/submissions/71d2e3aa-62d7-4a52-834b-f8c138c6ff69

import Definitions.hex_c6.hex_91.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_CoefficientLeOperatorNorm
import Definitions.hex_c1.hex_b7.Def_Formalism_LatticeRigidity_HeightMinimum_PowFinrankEqZeroOfTracePow
import Definitions.hex_90.hex_d5.Def_Formalism_LogSumExpBounds_IsoTransfer
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_d3.hex_9e.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExtensionInterSubspace
import Theorems.hex_f8.hex_13.Thm_Formalism_HermitianLatticeCounting_P_hsG_nonneg
import Theorems.hex_08.hex_ed.Thm_Formalism_HermitianLatticeCounting_P_unitary_leftG
import Theorems.hex_93.hex_89.Thm_Formalism_HermitianLatticeCounting_P_opnorm_unitary_exp_le
import Theorems.hex_16.hex_22.Thm_Formalism_HN_sizeMu
import Theorems.hex_08.hex_4e.Thm_Formalism_HN_slopeIneqMean
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply



set_option autoImplicit false
open Formalism.HermitianLatticeCounting.S7 Finset MeasureTheory
open scoped ComplexOrder
open Formalism.NuclearRankWeightBounds.D (lead hs q0)
open Matrix
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
open NumberField
namespace Formalism.HermitianLatticeCounting.P
theorem _root_.solution : TauLip := by
  intro K V ι _ _ _ _ _ _ _ _ _ _ b X k Y hX hk hY L hL hL0
  have hX'u : ∀ v, IsUnit (X v * (k v * NormedSpace.exp (Y v))).det := by
    intro v
    rw [Matrix.det_mul, Matrix.det_mul]
    refine (hX v).mul (IsUnit.mul ?_ ?_)
    · have h1 := unitary_leftG (hk v)
      have h2 := congrArg Matrix.det h1
      rw [Matrix.det_mul, Matrix.det_one] at h2
      exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h2)
    · exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
  have hop : ∀ v, Formalism.HN.opNormAt b (fun v => X v * (k v * NormedSpace.exp (Y v))) b X v
      (LinearMap.id : V →ₗ[K] V) ≤ Real.exp (hsG (Y v)) := by
    intro v
    unfold Formalism.HN.opNormAt
    have e : (X v)⁻¹ * (LinearMap.toMatrix b b (LinearMap.id : V →ₗ[K] V)).map v.embedding
        * (X v * (k v * NormedSpace.exp (Y v))) = k v * NormedSpace.exp (Y v) := by
      rw [LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
        ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hX v), Matrix.one_mul]
    rw [e]
    exact opnorm_unitary_exp_le (hk v) (Y v)
  have hop0 : ∀ v, 0 ≤ Formalism.HN.opNormAt b (fun v => X v * (k v * NormedSpace.exp (Y v))) b X v
      (LinearMap.id : V →ₗ[K] V) := fun v => norm_nonneg _
  have hht : Formalism.HN.htMap b (fun v => X v * (k v * NormedSpace.exp (Y v))) b X
      (LinearMap.id : V →ₗ[K] V) ≤ 2 * ((1 / (Formalism.HN.nPl K : ℝ)) * ∑ v, hsG (Y v)) := by
    unfold Formalism.HN.htMap
    rw [show 2 * ((1 / (Formalism.HN.nPl K : ℝ)) * ∑ v, hsG (Y v))
      = (1 / (Formalism.HN.nPl K : ℝ)) * ∑ v, 2 * hsG (Y v) by rw [← Finset.mul_sum]; ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro v _
    have h1 := hop v
    have h0 := hop0 v
    generalize Formalism.HN.opNormAt b (fun v => X v * (k v * NormedSpace.exp (Y v))) b X v
      (LinearMap.id : V →ₗ[K] V) = o at *
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
      exact hsG_nonneg _
    · rw [Real.log_le_iff_le_exp (by positivity), two_mul, Real.exp_add, sq]
      exact mul_le_mul h1 h1 h0 (Real.exp_pos _).le
  have s1 := Formalism.HN.sizeMu K V ι b X hX L hL hL0
  have s2 := Formalism.HN.sizeMu K V ι b (fun v => X v * (k v * NormedSpace.exp (Y v))) hX'u L hL hL0
  dsimp only at s1 s2
  obtain ⟨-, -, -, hl, -, -⟩ := s1
  obtain ⟨-, -, -, hl', -, -⟩ := s2
  have hmap : L.map ((LinearMap.id : V →ₗ[K] V).restrictScalars (𝓞 K)) = L := by
    ext x; simp
  obtain ⟨-, hB⟩ := Formalism.HN.slopeIneqMean K V ι V ι b
    (fun v => X v * (k v * NormedSpace.exp (Y v))) b X hX'u hX LinearMap.id L hL
    (by rw [hmap]; exact hL0)
  have h3 := (hB L hL (by rw [hmap])).2 (fun x _ y _ h => h)
  unfold Formalism.HN.muMaxDef at h3
  rw [hl, hl', ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith
end Formalism.HermitianLatticeCounting.P
