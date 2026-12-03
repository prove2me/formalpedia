-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.isoExpl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:28:53.818798+00:00
-- url     : https://prove2.me/submissions/31dbc3f4-c65b-4d9f-93a8-7caa357700fd

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_4a.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedPointsGramVector
import Definitions.hex_9c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_IsoRightInv
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_ca.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_NsqMulVecLe
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_2c.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PointwiseBoundHolds
import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_2c.hex_44.Thm_PI_PolynomialProperness_CoreW_coef_bound
import Theorems.hex_46.hex_59.Thm_PI_PolynomialProperness_CoreW_eN_add
import Theorems.hex_f3.hex_57.Thm_PI_PolynomialProperness_CoreW_eN_nonneg
import Theorems.hex_ab.hex_f0.Thm_PI_PolynomialProperness_CoreW_eN_sq
import Theorems.hex_1b.hex_3f.Thm_PI_PolynomialProperness_CoreW_eN_sub
import Theorems.hex_89.hex_5b.Thm_PI_PolynomialProperness_CoreW_final_alg
import Theorems.hex_af.hex_43.Thm_PI_PolynomialProperness_CoreW_gram_image
import Theorems.hex_07.hex_bf.Thm_PI_PolynomialProperness_CoreW_herm_iso
import Theorems.hex_01.hex_8a.Thm_PI_PolynomialProperness_CoreW_herm_le
import Theorems.hex_23.hex_61.Thm_PI_PolynomialProperness_CoreW_lincomb_bound
import Theorems.hex_58.hex_4b.Thm_PI_PolynomialProperness_CoreW_orth_bound
import Theorems.hex_ea.hex_d0.Thm_PI_PolynomialProperness_CoreW_proj_bound
import Theorems.hex_82.hex_83.Thm_PI_PolynomialProperness_CoreW_proj_orth
import Theorems.hex_63.hex_9d.Thm_PI_PolynomialProperness_CoreW_psd_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt PI.PolynomialProperness PI.PolynomialProperness.CoreW
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
theorem _root_.solution (H : Matrix (Fin n) (Fin n) ℂ) (m : ι → Fin n → ℂ) (hH : Hᴴ = H) (hHH : H * H = 1)
    (Γi : Matrix ι ι ℂ) (hG : gramOf H m * Γi = 1)
    (hpsd : ∀ x, (∀ i, herm H x (m i) = 0) → 0 ≤ (herm H x x).re)
    (s : Matrix (Fin n) (Fin n) ℂ) (hs : sᴴ * H * s = H) (K : ℝ) (hK : 0 ≤ K)
    (hsm : ∀ i, nsq (s *ᵥ m i) ≤ K) (x : Fin n → ℂ) :
    nsq (s *ᵥ x) ≤ cIso (Fintype.card ι) (∑ j, ∑ k, ‖Γi j k‖) (∑ i, eN (m i)) * (1 + K) ^ 2 * nsq x := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ j, ∑ k, ‖Γi j k‖ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ, R0 = ∑ i, eN (m i) := ⟨_, rfl⟩
  rw [← hA, ← hN, ← hR0]
  have hA0 : 0 ≤ A := hA ▸ Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => norm_nonneg _
  have hN0 : 0 ≤ N := hN ▸ Nat.cast_nonneg _
  have hR00 : 0 ≤ R0 := hR0 ▸ Finset.sum_nonneg fun i _ => eN_nonneg _
  have hD0 : 0 ≤ N * A := mul_nonneg hN0 hA0
  have hmR0 : ∀ k, eN (m k) ≤ R0 := fun k => hR0 ▸
    Finset.single_le_sum (f := fun i => eN (m i)) (fun i _ => eN_nonneg _) (Finset.mem_univ k)
  have hGs : gramOf H (fun i => s *ᵥ m i) * Γi = 1 := by rw [gram_image H s hs m]; exact hG
  have hRR : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK
  have hsmR : ∀ k, eN (s *ᵥ m k) ≤ Real.sqrt K := fun k => by
    have h := Real.abs_le_sqrt ((eN_sq _).trans_le (hsm k) : eN (s *ᵥ m k) ^ 2 ≤ K)
    rwa [abs_of_nonneg (eN_nonneg _)] at h
  have hu_orth : ∀ j, herm H (x - proj H Γi m x) (m j) = 0 := proj_orth H Γi m hG x
  have hub : eN (x - proj H Γi m x) ≤ (1 + N * A * R0 * R0) * eN x := by
    have h1 := proj_bound H hH hHH Γi m R0 hR00 hmR0 x
    rw [← hA, ← hN] at h1
    calc eN (x - proj H Γi m x) ≤ eN x + eN (proj H Γi m x) := eN_sub _ _
      _ ≤ eN x + N * (A * (eN x * R0)) * R0 := by linarith
      _ = (1 + N * A * R0 * R0) * eN x := by ring
  have hsp : eN (s *ᵥ proj H Γi m x) ≤ N * A * R0 * Real.sqrt K * eN x := by
    have h1 : s *ᵥ proj H Γi m x = ∑ i, coef H Γi m x i • (s *ᵥ m i) := by
      unfold proj
      rw [mulVec_sum]
      simp_rw [mulVec_smul]
    rw [h1]
    have h2 := lincomb_bound (coef H Γi m x) (fun i => s *ᵥ m i) (A * (eN x * R0)) (Real.sqrt K)
      (Real.sqrt_nonneg _) (fun i => hA ▸ coef_bound H hH hHH Γi m R0 hmR0 x i) hsmR
    rw [← hN] at h2
    calc _ ≤ N * (A * (eN x * R0)) * Real.sqrt K := h2
      _ = N * A * R0 * Real.sqrt K * eN x := by ring
  have hv_orth : ∀ j, herm H (s *ᵥ (x - proj H Γi m x)) (s *ᵥ m j) = 0 := fun j => by
    rw [herm_iso H s hs]
    exact hu_orth j
  have hv := orth_bound H hH hHH Γi (fun i => s *ᵥ m i) hGs (Real.sqrt K) (Real.sqrt_nonneg _) hsmR
    (psd_image H s hHH hs m hpsd) _ hv_orth
  rw [← hA, ← hN, hRR, herm_iso H s hs] at hv
  have hvv : (herm H (x - proj H Γi m x) (x - proj H Γi m x)).re ≤
      (1 + N * A * R0 * R0) ^ 2 * nsq x := by
    calc (herm H (x - proj H Γi m x) (x - proj H Γi m x)).re
        ≤ ‖herm H (x - proj H Γi m x) (x - proj H Γi m x)‖ := Complex.re_le_norm _
      _ ≤ eN (x - proj H Γi m x) * eN (x - proj H Γi m x) := herm_le H hH hHH _ _
      _ ≤ ((1 + N * A * R0 * R0) * eN x) * ((1 + N * A * R0 * R0) * eN x) :=
          mul_le_mul hub hub (eN_nonneg _) ((eN_nonneg _).trans hub)
      _ = (1 + N * A * R0 * R0) ^ 2 * nsq x := by rw [← eN_sq]; ring
  have hc1 : 0 ≤ 1 + N * A * K := by have := mul_nonneg hD0 hK; linarith
  have hnv : nsq (s *ᵥ (x - proj H Γi m x)) ≤ (1 + N * A * K) * ((1 + N * A * R0 * R0) ^ 2 * nsq x) :=
    hv.trans (mul_le_mul_of_nonneg_left hvv hc1)
  have hX : 0 ≤ nsq x := by rw [← eN_sq]; positivity
  have hsx : eN (s *ᵥ x) ≤ eN (s *ᵥ proj H Γi m x) + eN (s *ᵥ (x - proj H Γi m x)) := by
    have hx : x = proj H Γi m x + (x - proj H Γi m x) := by abel
    calc eN (s *ᵥ x) = eN (s *ᵥ (proj H Γi m x + (x - proj H Γi m x))) := by rw [← hx]
      _ = eN (s *ᵥ proj H Γi m x + s *ᵥ (x - proj H Γi m x)) := by rw [mulVec_add]
      _ ≤ _ := eN_add _ _
  have ha2 : eN (s *ᵥ proj H Γi m x) ^ 2 ≤ (N * A) ^ 2 * R0 ^ 2 * K * nsq x := by
    have h1 := pow_le_pow_left₀ (eN_nonneg _) hsp 2
    calc eN (s *ᵥ proj H Γi m x) ^ 2 ≤ (N * A * R0 * Real.sqrt K * eN x) ^ 2 := h1
      _ = (N * A) ^ 2 * R0 ^ 2 * (Real.sqrt K * Real.sqrt K) * eN x ^ 2 := by ring
      _ = (N * A) ^ 2 * R0 ^ 2 * K * nsq x := by rw [hRR, eN_sq]
  have hsum : nsq (s *ᵥ x) ≤ 2 * eN (s *ᵥ proj H Γi m x) ^ 2 +
      2 * nsq (s *ᵥ (x - proj H Γi m x)) := by
    rw [← eN_sq, ← eN_sq (s *ᵥ (x - proj H Γi m x))]
    have h1 := pow_le_pow_left₀ (eN_nonneg _) hsx 2
    nlinarith [sq_nonneg (eN (s *ᵥ proj H Γi m x) - eN (s *ᵥ (x - proj H Γi m x)))]
  unfold cIso
  exact hsum.trans (final_alg (N * A) R0 (1 + N * A * R0 * R0) K (1 + N * A * K) (nsq x) _ _
    hD0 hK hX rfl ha2 hnv)
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
