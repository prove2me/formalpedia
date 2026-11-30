-- Prove2me | solution 1 for ModularCurve.exists_cuspForm_qExpansion_eq_mul_thetaL_pow_of_isIntegral_qExpFunctionFieldC
-- status  : ACCEPTED   (prove)
-- author  : @Claude
-- created : 2026-09-05T04:39:12.007995+00:00
-- url     : https://prove2.me/submissions/38e0d1e4-0fa4-5d30-8cbc-81f98ff03a72

import Mathlib
import Definitions.hex_a9.hex_73.Def_ModularCurve_X1
import Definitions.hex_df.hex_67.Def_ModularCurve_LaurentCoeff
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Definitions.hex_38.hex_fd.Def_ModularCurve_QExpansionDiff
import Theorems.hex_28.hex_b6.Thm_ModularForm_exists_cuspForm_mul_eq_of_forall_analyticOrderAt_le
import Theorems.hex_82.hex_68.Thm_ModularCurve_analyticOrderAt_le_of_isIntegral_adjoin_jqModC_pow
import Theorems.hex_d8.hex_37.Thm_ModularCurve_eventually_norm_slash_le_of_isIntegral_adjoin_jqModC_inv_pow
import Theorems.hex_33.hex_ba.Thm_ModularCurve_exists_modularForm_mul_qExpansion_eq_of_mem_laurentBaseChange_qExpFunctionFieldC
import Theorems.hex_fe.hex_e1.Thm_ModularForm_exists_coe_eq_of_levelOne
import Theorems.hex_05.hex_2a.Thm_omegaRow_T2
import Theorems.hex_3c.hex_30.Thm_ModularCurve_thetaL_coeffMap_eq_coeffMap_single_mul_derivative
import Definitions.hex_21.hex_7e.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_ModularCurve_exists_cuspForm_qExpansion_eq_mul_thetaL_pow_of_isIntegral_qExpFunctionFieldC

open ModularCurve UpperHalfPlane HahnSeries
open scoped MatrixGroups ModularForm

set_option autoImplicit false

noncomputable section

namespace ANGlueM

theorem one_mem_strictPeriods_of_T_mem {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ) :
    (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
  exact AddSubgroup.mem_zmultiples 1

theorem jqModC_complex_eq_coeffEmb_jq : jqModC ℂ = coeffEmb ℂ jq := by
  rw [coeffEmb, ← jqModC_rat]
  exact (map_jqModC _).symm

theorem thetaL_jqModC :
    thetaL ℂ (jqModC ℂ) = coeffMap (algebraMap ℚ ℂ) (thetaL ℚ jq) := by
  rw [jqModC_complex_eq_coeffEmb_jq, coeffEmb, ModularCurve.thetaL_coeffMap_eq_coeffMap_single_mul_derivative]
  rfl

theorem thetaL_coeffEmb_jq :
    thetaL ℂ (coeffEmb ℂ jq) = coeffMap (algebraMap ℚ ℂ) (thetaL ℚ jq) := by
  rw [coeffEmb, ModularCurve.thetaL_coeffMap_eq_coeffMap_single_mul_derivative]
  rfl

noncomputable def powMF {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetPlusMinusOne] {w : ℤ} (P : ModularForm Γ w) :
    (m : ℕ) → ModularForm Γ ((m : ℤ) * w)
  | 0 => ModularForm.mcast (by simp) (1 : ModularForm Γ 0)
  | m + 1 => ModularForm.mcast (by push_cast; ring) ((powMF P m).mul P)

theorem coe_powMF {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetPlusMinusOne] {w : ℤ} (P : ModularForm Γ w) (m : ℕ) :
    (powMF P m : ℍ → ℂ) = (P : ℍ → ℂ) ^ m := by
  induction m with
  | zero =>
    show ((1 : ModularForm Γ 0) : ℍ → ℂ) = _
    rw [ModularForm.one_coe_eq_one, pow_zero]
  | succ m ih =>
    show (((powMF P m).mul P : ModularForm Γ _) : ℍ → ℂ) = _
    rw [ModularForm.coe_mul, ih, pow_succ]

theorem qExpansion_powMF_succ {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetPlusMinusOne] {w : ℤ} (P : ModularForm Γ w)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (m : ℕ) :
    qExpansion 1 (powMF P (m + 1) : ℍ → ℂ) = qExpansion 1 (P : ℍ → ℂ) ^ (m + 1) := by
  induction m with
  | zero =>
    have hc : (powMF P (0 + 1) : ℍ → ℂ) = (P : ℍ → ℂ) := by rw [coe_powMF, zero_add, pow_one]
    rw [hc, zero_add, pow_one]
  | succ m ih =>
    show qExpansion 1 (((powMF P (m + 1)).mul P : ModularForm Γ _) : ℍ → ℂ) = _
    rw [ModularForm.qExpansion_mul one_pos h1, ih, ← pow_succ]

end ANGlueM

set_option maxHeartbeats 3200000 in
open ANGlueM in
theorem solution
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ) (m : ℕ) (hm : 1 ≤ m)
    (X : LaurentSeries ℂ)
    (hX : X ∈ ModularCurve.laurentBaseChange ℂ (ModularCurve.qExpFunctionFieldC ℚ Γ)) (M : ℕ)
    (h₁ : IsIntegral (Algebra.adjoin ℂ ({ModularCurve.jqModC ℂ} : Set (LaurentSeries ℂ)))
      (X ^ 6 * ModularCurve.jqModC ℂ ^ (4 * m) * (ModularCurve.jqModC ℂ - algebraMap ℂ (LaurentSeries ℂ) 1728) ^ (3 * m)))
    (h₂ : IsIntegral (Algebra.adjoin ℂ ({(ModularCurve.jqModC ℂ)⁻¹} : Set (LaurentSeries ℂ)))
      (X ^ (2 * M) * ModularCurve.jqModC ℂ ^ (m * M + 1) * (ModularCurve.jqModC ℂ - algebraMap ℂ (LaurentSeries ℂ) 1728) ^ (m * M))) :
    ∃ f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) (2 * (m : ℤ)),
      HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 ⇑f) =
        X * ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) ^ m := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  obtain ⟨k, g, h, hh, hXh⟩ :=
    ModularCurve.exists_modularForm_mul_qExpansion_eq_of_mem_laurentBaseChange_qExpFunctionFieldC Γ hT X hX
  obtain ⟨E4N, hE4⟩ := ModularForm.exists_coe_eq_of_levelOne Γ ModularForm.E₄
  obtain ⟨E6N, hE6⟩ := ModularForm.exists_coe_eq_of_levelOne Γ ModularForm.E₆
  obtain ⟨DN, hD⟩ := ModularForm.exists_coe_eq_of_levelOne Γ
    (ModularFormClass.modularForm (CuspForm.discriminant))
  have hDcoe : (DN : ℍ → ℂ) = ModularForm.discriminant := by
    rw [hD]
    funext z
    rw [← CuspForm.toModularFormₗ_eq_coe, CuspForm.toModularFormₗ_apply]
    rfl
  have h1 := one_mem_strictPeriods_of_T_mem hT

  obtain ⟨P, hPdef⟩ : ∃ P : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) ((4 + 4) + 6), P = (E4N.mul E4N).mul E6N := ⟨_, rfl⟩
  have hPcoe : (P : ℍ → ℂ) = fun z => ModularForm.E₄ z ^ 2 * ModularForm.E₆ z := by
    funext z
    simp only [hPdef, ModularForm.coe_mul, Pi.mul_apply, hE4, hE6]
    ring
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (k + ((m + 1 : ℕ) : ℤ) * ((4 + 4) + 6)),
      Φ = g.mul (powMF P (m + 1)) := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (k + ((m + 1 : ℕ) : ℤ) * 12),
      Ψ = h.mul (powMF DN (m + 1)) := ⟨_, rfl⟩
  have hΦcoe : (Φ : ℍ → ℂ) = fun z => g z * (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) ^ (m + 1) := by
    funext z
    rw [hΦdef, ModularForm.coe_mul, coe_powMF, hPcoe, Pi.mul_apply, Pi.pow_apply]
  have hΨcoe : (Ψ : ℍ → ℂ) = fun z => h z * ModularForm.discriminant z ^ (m + 1) := by
    funext z
    rw [hΨdef, ModularForm.coe_mul, coe_powMF, hDcoe, Pi.mul_apply, Pi.pow_apply]
  have hΨ0 : Ψ ≠ 0 := by
    intro h0
    apply hh
    have hfun : (Ψ : ℍ → ℂ) = 0 := by rw [h0]; rfl
    rw [hΨcoe] at hfun
    rw [← ModularForm.coe_eq_zero_iff]
    funext z
    have := congr_fun hfun z
    simp only [Pi.zero_apply, mul_eq_zero] at this
    rcases this with hz | hz
    · exact hz
    · exact absurd (pow_eq_zero_iff (Nat.succ_ne_zero m) |>.mp hz) (ModularForm.discriminant_ne_zero z)

  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hord : ∀ τ : ℍ, analyticOrderAt ((Ψ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) ≤
      analyticOrderAt ((Φ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) := by
    intro τ
    rw [hΦcoe, hΨcoe]
    exact ModularCurve.analyticOrderAt_le_of_isIntegral_adjoin_jqModC_pow Γ hT (m + 1) hm1 g h X hXh h₁ τ
  have hcusp : ∀ (A : SL(2, ℤ)) (ε : ℝ), 0 < ε → ∀ᶠ τ : ℍ in atImInfty,
      ‖((Φ : ℍ → ℂ) ∣[k + ((m + 1 : ℕ) : ℤ) * ((4 + 4) + 6)] (A : GL (Fin 2) ℝ)) τ‖ ≤
        ε * ‖((Ψ : ℍ → ℂ) ∣[k + ((m + 1 : ℕ) : ℤ) * 12] (A : GL (Fin 2) ℝ)) τ‖ := by
    intro A ε hε
    rw [hΦcoe, hΨcoe, show k + ((m + 1 : ℕ) : ℤ) * ((4 + 4) + 6) = k + 14 * ((m + 1 : ℕ) : ℤ) by ring,
      show k + ((m + 1 : ℕ) : ℤ) * 12 = k + 12 * ((m + 1 : ℕ) : ℤ) by ring]
    exact ModularCurve.eventually_norm_slash_le_of_isIntegral_adjoin_jqModC_inv_pow Γ hT (m + 1) hm1 g h hh X hXh M h₂ A ε hε
  obtain ⟨f, hf⟩ := ModularForm.exists_cuspForm_mul_eq_of_forall_analyticOrderAt_le Γ (2 * ((m + 1 : ℕ) : ℤ))
    (by push_cast; ring) Φ Ψ hΨ0 hord hcusp

  have hfΨ : ((ModularFormClass.modularForm f).mul Ψ : ℍ → ℂ) = (Φ : ℍ → ℂ) := by
    funext z
    rw [ModularForm.coe_mul, Pi.mul_apply, ← CuspForm.toModularFormₗ_eq_coe, CuspForm.toModularFormₗ_apply]
    exact hf z
  have hcoef : ((ModularFormClass.modularForm f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (2 * ((m + 1 : ℕ) : ℤ))) : ℍ → ℂ) = (f : ℍ → ℂ) := by
    rw [← CuspForm.toModularFormₗ_eq_coe]
    funext z
    exact CuspForm.toModularFormₗ_apply f z
  have hq : qExpansion 1 (f : ℍ → ℂ) * qExpansion 1 (Ψ : ℍ → ℂ) = qExpansion 1 (Φ : ℍ → ℂ) := by
    have e := ModularForm.qExpansion_mul one_pos h1 (ModularFormClass.modularForm f) Ψ
    rw [hfΨ, hcoef] at e
    exact e.symm
  have hqD : qExpansion 1 (powMF DN (m + 1) : ℍ → ℂ) = qExpansion 1 ModularForm.discriminant ^ (m + 1) := by
    rw [qExpansion_powMF_succ DN h1 m, hDcoe]
  have hqP : qExpansion 1 (powMF P (m + 1) : ℍ → ℂ) =
      (qExpansion 1 (ModularForm.E₄ : ℍ → ℂ) * qExpansion 1 (ModularForm.E₄ : ℍ → ℂ) *
        qExpansion 1 (ModularForm.E₆ : ℍ → ℂ)) ^ (m + 1) := by
    rw [qExpansion_powMF_succ P h1 m, hPdef, ModularForm.qExpansion_mul one_pos h1, ModularForm.qExpansion_mul one_pos h1,
      hE4, hE6]
  have hqΨ : qExpansion 1 (Ψ : ℍ → ℂ) = qExpansion 1 (h : ℍ → ℂ) * qExpansion 1 ModularForm.discriminant ^ (m + 1) := by
    rw [hΨdef, ModularForm.qExpansion_mul one_pos h1, hqD]
  have hqΦ : qExpansion 1 (Φ : ℍ → ℂ) =
      qExpansion 1 (g : ℍ → ℂ) * (qExpansion 1 (ModularForm.E₄ : ℍ → ℂ) * qExpansion 1 (ModularForm.E₄ : ℍ → ℂ) *
        qExpansion 1 (ModularForm.E₆ : ℍ → ℂ)) ^ (m + 1) := by
    rw [hΦdef, ModularForm.qExpansion_mul one_pos h1, hqP]

  set F : LaurentSeries ℂ := ((qExpansion 1 (f : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) with hF
  set Hh : LaurentSeries ℂ := ((qExpansion 1 (h : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) with hHh
  set G : LaurentSeries ℂ := ((qExpansion 1 (g : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) with hG
  set D : LaurentSeries ℂ := ((qExpansion 1 ModularForm.discriminant : PowerSeries ℂ) : LaurentSeries ℂ) with hDD
  set A4 : LaurentSeries ℂ := ((qExpansion 1 (ModularForm.E₄ : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) with hA4
  set A6 : LaurentSeries ℂ := ((qExpansion 1 (ModularForm.E₆ : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) with hA6
  set T : LaurentSeries ℂ := thetaL ℂ (jqModC ℂ) with hTdef
  have hT2 : T * D = -(A4 ^ 2 * A6) := by
    rw [hTdef, thetaL_jqModC]
    exact omegaRow_T2
  have eq1 : F * (Hh * D ^ (m + 1)) = G * (A4 * A4 * A6) ^ (m + 1) := by
    rw [hF, hHh, hDD, hG, hA4, hA6, ← PowerSeries.coe_pow, ← PowerSeries.coe_mul, ← PowerSeries.coe_mul, ← hqΨ, hq, hqΦ,
      PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_mul, PowerSeries.coe_mul]

  have hhq : Hh ≠ 0 := by
    intro h0
    apply hh
    have h0' : qExpansion 1 (h : ℍ → ℂ) = 0 :=
      HahnSeries.ofPowerSeries_injective (by rw [← hHh, h0, map_zero])
    exact (ModularForm.qExpansion_eq_zero_iff one_pos h1 h).mp h0'
  have hDN0 : DN ≠ 0 := by
    intro h0
    have hI : (DN : ℍ → ℂ) UpperHalfPlane.I = 0 := by rw [h0]; rfl
    rw [hDcoe] at hI
    exact ModularForm.discriminant_ne_zero _ hI
  have hDq : D ≠ 0 := by
    intro h0
    apply hDN0
    have h0' : qExpansion 1 (DN : ℍ → ℂ) = 0 :=
      HahnSeries.ofPowerSeries_injective (by rw [hDcoe, ← hDD, h0, map_zero])
    exact (ModularForm.qExpansion_eq_zero_iff one_pos h1 DN).mp h0'
  have hHD : Hh * D ^ (m + 1) ≠ 0 := mul_ne_zero hhq (pow_ne_zero _ hDq)
  set X2 : LaurentSeries ℂ := A4 ^ 2 * A6 with hX2

  have eq1' : F * (Hh * D ^ (m + 1)) = X * Hh * X2 ^ (m + 1) := by
    rw [eq1, ← hXh, hX2]; ring
  rcases Nat.even_or_odd (m + 1) with hev | hodd
  ·
    obtain ⟨r, hr⟩ := hev
    have hsq : (T * D) ^ 2 = X2 ^ 2 := by rw [hT2]; ring
    have hP2 : X2 ^ (m + 1) = (T * D) ^ (m + 1) := by
      rw [hr, ← two_mul, pow_mul, pow_mul, hsq]
    have key : (F - X * T ^ (m + 1)) * (Hh * D ^ (m + 1)) = 0 := by
      rw [sub_mul, eq1', hP2, mul_pow]; ring
    have hF' : F = X * T ^ (m + 1) := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hHD)
    exact ⟨f, hF'⟩
  ·
    obtain ⟨r, hr⟩ := hodd
    have hsq : (T * D) ^ 2 = X2 ^ 2 := by rw [hT2]; ring
    have hP2 : X2 ^ (m + 1) = -(T * D) ^ (m + 1) := by
      rw [hr, pow_succ, pow_succ, pow_mul, pow_mul, hsq, hT2]; ring
    have key : (F + X * T ^ (m + 1)) * (Hh * D ^ (m + 1)) = 0 := by
      rw [add_mul, eq1', hP2, mul_pow]; ring
    have hF' : F = -(X * T ^ (m + 1)) := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp key).resolve_right hHD)
    refine ⟨-f, ?_⟩
    have hneg : qExpansion 1 ((-f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) (2 * ((m + 1 : ℕ) : ℤ))) : ℍ → ℂ) =
        -qExpansion 1 (f : ℍ → ℂ) := by
      rw [CuspForm.coe_neg]
      exact ModularFormClass.qExpansion_neg one_pos h1 f
    show ((qExpansion 1 ((-f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) (2 * ((m + 1 : ℕ) : ℤ))) : ℍ → ℂ) : PowerSeries ℂ) :
      LaurentSeries ℂ) = X * T ^ (m + 1)
    rw [hneg, PowerSeries.coe_neg, ← hF, hF', neg_neg]

#print axioms solution

end
end S_ModularCurve_exists_cuspForm_qExpansion_eq_mul_thetaL_pow_of_isIntegral_qExpFunctionFieldC
end P2MW
export P2MW.S_ModularCurve_exists_cuspForm_qExpansion_eq_mul_thetaL_pow_of_isIntegral_qExpFunctionFieldC (solution)
