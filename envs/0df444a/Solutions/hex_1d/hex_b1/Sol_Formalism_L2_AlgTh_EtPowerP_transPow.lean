-- Prove2me | solution 1 for Formalism.L2.AlgTh.EtPowerP.transPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:16:13.452634+00:00
-- url     : https://prove2.me/submissions/278eb100-ceaf-4e77-ac0b-25e6ad10795d

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_48.hex_bb.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtPower
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_f7.hex_9d.Thm_Formalism_L2_Th1_E_Main_fac_exists
import Theorems.hex_52.hex_ea.Thm_Formalism_L2_Th1_E_Main_unitAt_one
import Theorems.hex_91.hex_b2.Thm_Formalism_L2_Th1_E_facShape
import Theorems.hex_99.hex_a5.Thm_Formalism_L2_Th1_E_intRules
import Theorems.hex_66.hex_27.Thm_Formalism_L2_Th1_E_transPower
import Theorems.hex_36.hex_99.Thm_Formalism_L2_Th1_E_unitAtRules
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply


section
open PowerSeries
noncomputable section
namespace Formalism.L2.AlgTh
namespace EtPowerP
open Formalism.L2.Th1.E Formalism.L2.Th1.E.Main
private theorem exists_unitAt_prod_pow {K : Type} [NormedField K] [IsUltrametricDist K]
    (s : Finset ℕ) (F : ℕ → K⟦X⟧) (m : ℕ → ℕ) (h : ∀ j ∈ s, ∃ e, UnitAt e (F j)) :
    ∃ E, UnitAt E (∏ j ∈ s, F j ^ m j) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact ⟨0, by simpa using (Main.unitAt_one : UnitAt 0 (1 : K⟦X⟧))⟩
  · intro a s ha ih h
    obtain ⟨e, he⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨E, hE⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨hmul, hpow, -⟩ := unitAtRules K
    rw [Finset.prod_insert ha]
    exact ⟨e * m a + E, hmul _ _ _ _ (hpow _ _ _ he) hE⟩
private theorem eq_and_eq_one_of_C_mul_X_pow_eq {K : Type} [Field K] {E n : ℕ} {b : K} {h : K⟦X⟧}
    (hh : constantCoeff h = 1) (heq : C b * X ^ n = X ^ E * h) : E = n ∧ b = 1 := by
  have h1 := congrArg (coeff E) heq
  rw [coeff_C_mul_X_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, hh] at h1
  split_ifs at h1 with hE
  · exact ⟨hE, h1⟩
  · exact absurd h1 zero_ne_one
end EtPowerP
open Formalism.L2.Th1.E EtPowerP
end Formalism.L2.AlgTh
end
end

set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.AlgTh.EtPowerP
open Formalism.L2.Th1.E Formalism.L2.Th1.E.Main
namespace Formalism.L2.AlgTh.EtPowerP
theorem _root_.solution {K : Type} [NormedField K] [IsUltrametricDist K] [DecidableEq K]
    (W : WeierstrassCurve K) (hW : IntCurve W) {T : Type} [AddCommGroup T]
    (π : T →+ W.toAffine.Point) (G : T → K⟦X⟧) (hI : IntPts W π) (hG : IsTransSys W π G)
    (t : T) (N : ℕ) (hN : 0 < N) (hNt : N • π t = 0) (ht : π t ≠ 0) :
    ‖constantCoeff (G t)‖ = 1 ∧ OneUnit ((C (constantCoeff (G t))⁻¹ * G t) ^ N) := by
  have hG' : (∀ s : T, π s = 0 → ∃ ε : K, ‖ε‖ = 1 ∧ G s = C ε * X) ∧
      (∀ s : T, π s ≠ 0 → constantCoeff (G s) ≠ 0) ∧ _ := hG
  obtain ⟨c, hc_eq⟩ : ∃ c, constantCoeff (G t) = c := ⟨_, rfl⟩
  have hc : c ≠ 0 := hc_eq ▸ hG'.2.1 t ht
  rw [hc_eq]
  have hfin : IsOfFinAddOrder (π t) := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, hN, hNt⟩
  have hpos : 0 < addOrderOf (π t) := hfin.addOrderOf_pos
  obtain ⟨k, hk⟩ : ∃ k, addOrderOf (π t) = k + 1 := ⟨addOrderOf (π t) - 1, by omega⟩
  have hne : ∀ j : ℕ, 1 ≤ j → j ≤ k → π (j • t) ≠ 0 := by
    intro j hj1 hjk
    rw [map_nsmul]
    exact nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  obtain ⟨ε, hε1, hε⟩ := hG'.1 0 (map_zero π)
  obtain ⟨ε', hε'1, hε'⟩ := hG'.1 ((k + 1) • t) (by rw [map_nsmul, ← hk]; exact addOrderOf_nsmul_eq_zero _)
  have hP := transPower K W T π G hG ε hε t k hne
  have hF : ∀ j ∈ Finset.range k, ∃ e, UnitAt e (C (px W (π t)) - xT W (π ((j + 1) • t))) := by
    intro j hj
    rw [Finset.mem_range] at hj
    exact fac_exists facShape W hW π hI ((j + 1) • t) t (hne (j + 1) (by omega) (by omega)) ht
  obtain ⟨E, a, V, ha, hV, hPi⟩ := exists_unitAt_prod_pow (Finset.range k)
    (fun j => C (px W (π t)) - xT W (π ((j + 1) • t))) (fun j => k - j) hF
  have hV' : constantCoeff V = 1 ∧ IntS V := hV
  have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha
  set m := ∑ j ∈ Finset.range k, (k - j) with hm
  have hprod : ∏ j ∈ Finset.range k, (C (c ^ 2) * (C (px W (π t)) - xT W (π ((j + 1) • t)))) ^ (k - j) =
      C ((c ^ 2) ^ m) * ∏ j ∈ Finset.range k, (C (px W (π t)) - xT W (π ((j + 1) • t))) ^ (k - j) := by
    rw [← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by simp only [mul_pow, map_pow]
  have hGt : G t = C c * (C c⁻¹ * G t) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hf0 : constantCoeff (C c⁻¹ * G t) = 1 := by
    rw [map_mul, constantCoeff_C, hc_eq, inv_mul_cancel₀ hc]
  rw [hc_eq, hprod, hPi, hε', hGt] at hP
  have hmain : C ε ^ k * C ε' * X ^ (k + 1) =
      C c ^ (k + 1) * (C c ^ 2) ^ m * C a * (X ^ E * ((C c⁻¹ * G t) ^ (k + 1) * V)) := by
    simp only [map_pow] at hP
    linear_combination hP
  have hD : c ^ (k + 1) * (c ^ 2) ^ m * a ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ (pow_ne_zero _ hc))) ha0
  have hh : constantCoeff ((C c⁻¹ * G t) ^ (k + 1) * V) = 1 := by
    rw [map_mul, map_pow, hf0, hV'.1, one_pow, one_mul]
  have key : C ((c ^ (k + 1) * (c ^ 2) ^ m * a)⁻¹ * (ε ^ k * ε')) * X ^ (k + 1) =
      X ^ E * ((C c⁻¹ * G t) ^ (k + 1) * V) := by
    have hD1 : C (c ^ (k + 1) * (c ^ 2) ^ m * a)⁻¹ * C (c ^ (k + 1) * (c ^ 2) ^ m * a) = (1 : K⟦X⟧) := by
      rw [← map_mul, inv_mul_cancel₀ hD, map_one]
    calc C ((c ^ (k + 1) * (c ^ 2) ^ m * a)⁻¹ * (ε ^ k * ε')) * X ^ (k + 1)
        = C (c ^ (k + 1) * (c ^ 2) ^ m * a)⁻¹ * (C ε ^ k * C ε' * X ^ (k + 1)) := by
          simp only [map_mul, map_pow]; try ring
      _ = C (c ^ (k + 1) * (c ^ 2) ^ m * a)⁻¹ * (C (c ^ (k + 1) * (c ^ 2) ^ m * a) *
            (X ^ E * ((C c⁻¹ * G t) ^ (k + 1) * V))) := by
          rw [hmain]; simp only [map_mul, map_pow]; try ring
      _ = X ^ E * ((C c⁻¹ * G t) ^ (k + 1) * V) := by rw [← mul_assoc, hD1, one_mul]
  obtain ⟨hE, hb⟩ := eq_and_eq_one_of_C_mul_X_pow_eq hh key
  subst hE
  have hDeq : c ^ (k + 1) * (c ^ 2) ^ m * a = ε ^ k * ε' := (inv_mul_eq_one₀ hD).1 hb
  have hcn : ‖c‖ = 1 := by
    have h1 : ‖c ^ (k + 1) * (c ^ 2) ^ m * a‖ = 1 := by
      rw [hDeq, norm_mul, norm_pow, hε1, hε'1, one_pow, one_mul]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, ha, mul_one, ← pow_mul, ← pow_add] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (by omega)).1 h1
  refine ⟨hcn, ?_⟩
  have hh1 : (C c⁻¹ * G t) ^ (k + 1) * V = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero (k + 1) (X_ne_zero : (X : K⟦X⟧) ≠ 0))
    rw [mul_one, ← key, hb, map_one, one_mul]
  obtain ⟨-, -, -, -, -, -, -, hpowU, hinvU, -⟩ := intRules K
  have hU : OneUnit ((C c⁻¹ * G t) ^ (k + 1)) := hinvU V _ hV (by rw [mul_comm]; exact hh1)
  obtain ⟨q, hq⟩ : k + 1 ∣ N := hk ▸ addOrderOf_dvd_of_nsmul_eq_zero hNt
  rw [hq, pow_mul]
  exact hpowU _ q hU
end Formalism.L2.AlgTh.EtPowerP
