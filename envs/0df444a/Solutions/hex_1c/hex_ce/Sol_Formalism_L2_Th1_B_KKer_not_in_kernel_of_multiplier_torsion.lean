-- Prove2me | solution 1 for Formalism.L2.Th1.B.KKer.not_in_kernel_of_multiplier_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:13:13.775167+00:00
-- url     : https://prove2.me/submissions/bf8636be-0ed4-4adc-9c3d-a0f83cff492c

import Mathlib
import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_80.hex_92.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementK
import Definitions.hex_36.hex_af.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NotInKernelOfMultiplierTorsion
import Theorems.hex_2c.hex_dd.Thm_Formalism_L2_Th1_B_KKer_norm_two
import Theorems.hex_34.hex_2e.Thm_Formalism_L2_Th1_B_KKer_norm_odd
import Theorems.hex_a8.hex_c3.Thm_Formalism_L2_Th1_B_KKer_norm_coe_unit_pow_four
import Theorems.hex_a2.hex_36.Thm_Formalism_L2_Th1_B_KKer_norm_sum_lt
import Theorems.hex_b4.hex_0a.Thm_P2M_Formalism_L2_Th1_B_KKer_norm_c__le_610d107d5c46
import Theorems.hex_4a.hex_2b.Thm_Formalism_L2_Th1_B_KKer_exists_order_two
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ef.hex_7e.Thm_Formalism_ELL_formal_group_points_no_torsion
import Theorems.hex_5e.hex_35.Thm_Formalism_ELL_formal_group_points_subgroup
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_dd.hex_32.Thm_Formalism_L2_Th1_B_Half_norm_x_le_one_of_not_in_kernel
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_8a.hex_d3.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_norm_two
import Theorems.hex_db.hex_3d.Thm_Formalism_L2_Th1_E_AnaSysW_px_ptW
import Theorems.hex_fa.hex_96.Thm_Formalism_L2_Th1_E_ScaledModelNorms_norm_two
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_75.hex_a3.Thm_Formalism_L2_Th1_E_ptWAdd
import Theorems.hex_3b.hex_5a.Thm_Formalism_L2_Th1_E_ptWZero
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_42.hex_2f.Thm_Formalism_L2_Th1_F_kerRepsExist
import Theorems.hex_ef.hex_13.Thm_Formalism_L2_Th1_F_mulStableIntegral
import Theorems.hex_21.hex_b1.Thm_Formalism_LT_TorsProof_norm_sum_lt
import Theorems.hex_ae.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qf21_degLE_sum__6ee0aca4d412
import Theorems.hex_3e.hex_6a.Thm_P2M_UpperTheory_Reformulated_B_Qf22_biHom_sum__dada144c4504
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.KKer
open Formalism.ELL (InFormalGroupPoints)
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW px IntCurve)
variable {L : PeriodPair} {ι : ℂ ≃+* ℂ_[2]} {W : WeierstrassCurve ℂ_[2]}
local notation "π" => ptW 2 L ι W
open Classical
namespace Formalism.L2.Th1.B.KKer
theorem _root_.solution (h1 : TwoTorsionKernelUnique) (h2 : TorsBound) (h3 : KapNorm) (h4 : KappaSum)
    (hU : Unif 2 L ι W) (hW : IntCurve W) (ha1 : ‖W.a₁‖ = 1) (α : ℂ) (b : ℤ_[2]) (hα : α ≠ 0)
    (hst : MulStable L α) (hb : ι α = ((b : ℚ_[2]) : ℂ_[2])) (hb1 : ‖b‖ = 1) (t1 : ℂ)
    (hαt1 : α * t1 ∈ L.lattice) (ht1 : t1 ∉ L.lattice) : ¬ InFormalGroupPoints (π t1) := by
  intro hE
  have hW' := hW
  obtain ⟨a1, a2, a3, a4, a6, hΔ⟩ := hW'
  have hM : Formalism.ELL.IntegralModel W := ⟨a1, a2, a3, a4, a6⟩
  have hIM : Formalism.L2.Th1.A.IntModel W := ⟨a1, a2, a3, a4, a6⟩
  have hsub := Formalism.ELL.formal_group_points_subgroup.{0} ℂ_[2] W hM hΔ
  have htor := Formalism.ELL.formal_group_points_no_torsion.{0} ℂ_[2] W hM hΔ
  have hadd := Formalism.L2.Th1.E.ptWAdd 2 L ι W hU
  have hzero := Formalism.L2.Th1.E.ptWZero 2 L ι W hU
  have hnsmul : ∀ (n : ℕ) (t : ℂ), π ((n : ℂ) * t) = n • π t := by
    intro n t
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, zero_nsmul]
      exact (hzero 0).2 (zero_mem _)
    | succ n ih =>
      rw [succ_nsmul, ← ih, ← hadd]
      congr 1
      push_cast
      ring
  have hE1n : ∀ (n : ℕ) (P : W.toAffine.Point), InFormalGroupPoints P → InFormalGroupPoints (n • P) := by
    intro n P hP
    induction n with
    | zero =>
      rw [zero_nsmul]
      trivial
    | succ n ih =>
      rw [succ_nsmul]
      exact (hsub _ _ ih hP).1
  have hcong : ∀ s t : ℂ, s - t ∈ L.lattice → π s = π t := by
    intro s t h
    have e : s = (s - t) + t := by ring
    rw [e, hadd, (hzero _).2 h, zero_add]
  have hcong' : ∀ s t : ℂ, π s = π t → s - t ∈ L.lattice := by
    intro s t h
    rw [← hzero]
    have e : π s = π (s - t) + π t := by
      rw [← hadd]
      congr 1
      ring
    rw [h] at e
    simpa using e.symm

  obtain ⟨T, n, hT, hn, -⟩ := Formalism.L2.Th1.F.mulStableIntegral L α hst
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    exact hα hn
  have hker : ∀ t : ℂ, α * t ∈ L.lattice → ((n.natAbs : ℕ) : ℂ) * t ∈ L.lattice := by
    intro t ht
    have hc : conj α = T - α := by linear_combination hT
    have e : (n : ℂ) * t = (T : ℂ) * (α * t) - α * (α * t) := by
      rw [← hn, hc]
      ring
    have hz : (n : ℂ) * t ∈ L.lattice := by
      rw [e]
      refine L.lattice.sub_mem ?_ (hst _ ht)
      have := L.lattice.smul_mem T ht
      simpa [zsmul_eq_mul] using this
    rcases Int.natAbs_eq n with h | h
    · have e2 : ((n.natAbs : ℕ) : ℂ) = (n : ℂ) := by
        rw [← Int.cast_natCast, ← h]
      rw [e2]
      exact hz
    · have e3 : ((n.natAbs : ℕ) : ℤ) = -n := by omega
      have e2 : ((n.natAbs : ℕ) : ℂ) = -(n : ℂ) := by
        rw [← Int.cast_natCast, e3, Int.cast_neg]
      rw [e2, neg_mul]
      exact L.lattice.neg_mem hz
  obtain ⟨a, m, hm, hN⟩ := Nat.exists_eq_two_pow_mul_odd (n := n.natAbs) (by simpa using hn0)
  have hA : ∀ t : ℂ, α * t ∈ L.lattice → InFormalGroupPoints (π t) → 2 ^ a • π t = 0 := by
    intro t ht hEt
    apply htor m (norm_odd hm) _ (hE1n _ _ hEt)
    rw [← mul_nsmul, ← hN, ← hnsmul]
    exact (hzero _).2 (hker t ht)

  have hQ0 : π t1 ≠ 0 := fun h => ht1 ((hzero _).1 h)
  obtain ⟨j, hj0, hj2⟩ := exists_order_two (π t1) hQ0 a (hA t1 hαt1 hE)
  have hπS : π (((2 ^ j : ℕ) : ℂ) * t1) = 2 ^ j • π t1 := hnsmul _ _
  have hαS : α * (((2 ^ j : ℕ) : ℂ) * t1) ∈ L.lattice := by
    have e : α * (((2 ^ j : ℕ) : ℂ) * t1) = ((2 ^ j : ℕ) : ℂ) * (α * t1) := by ring
    rw [e]
    have := L.lattice.smul_mem ((2 ^ j : ℕ) : ℤ) hαt1
    simpa [zsmul_eq_mul] using this
  have htSn : ((2 ^ j : ℕ) : ℂ) * t1 ∉ L.lattice := fun h => hj0 (by
    rw [← hπS]
    exact (hzero _).2 h)
  obtain ⟨S, hS⟩ := Formalism.L2.Th1.F.kerRepsExist L α hα hst
  obtain ⟨PS, hPS, hPSl⟩ := hS.2.2 _ hαS htSn
  have hπPS : π PS = 2 ^ j • π t1 := by
    rw [← hπS]
    exact (hcong _ _ hPSl).symm
  have hPS0 : π PS ≠ 0 := by
    rw [hπPS]
    exact hj0
  have hPS2 : π PS + π PS = 0 := by
    rw [hπPS]
    exact hj2
  have hPSE : InFormalGroupPoints (π PS) := by
    rw [hπPS]
    exact hE1n _ _ hE
  have h2n : ‖(2 : ℂ_[2])‖ = 2⁻¹ := norm_two
  have hx4 : ‖px W (π PS)‖ = 4 := (h1 ℂ_[2] W hW h2n ha1 (π PS) (π PS) hPS0 hPS2 hPSE).1
  have hxlt : ∀ P ∈ S, P ≠ PS → ‖px W (π P)‖ < 4 := by
    intro P hP hne
    by_cases hPE : InFormalGroupPoints (π P)
    · by_cases hP2 : π P + π P = 0
      · exfalso
        have hP0 : π P ≠ 0 := fun h => (hS.1 P hP).2 ((hzero _).1 h)
        have := (h1 ℂ_[2] W hW h2n ha1 (π PS) (π P) hPS0 hPS2 hPSE).2 hP0 hP2 hPE
        exact hne (hS.2.1 P hP PS hPS (hcong' _ _ this.symm))
      · exact h2 ℂ_[2] W hW h2n (π P) a (hA P (hS.1 P hP).1 hPE) hP2
    · exact lt_of_le_of_lt (Half.norm_x_le_one_of_not_in_kernel _ hPE) (by norm_num)
  have hκ : ∀ P ∈ S, ι (3 * L.weierstrassP P ^ 2 - L.g₂ / 4) =
      3 * (px W (π P) + W.b₂ / 12) ^ 2 - Formalism.L2.Th1.A.g₂ W / 4 := by
    intro P hP
    rw [Formalism.L2.Th1.E.AnaSysW.px_ptW hU P (hS.1 P hP).2, hU.1]
    simp only [Formalism.L2.Th1.E.AnaSysW.xc, map_sub, map_mul, map_pow, map_div₀, map_ofNat,
      sub_add_cancel]
  have hk16 : ‖ι (3 * L.weierstrassP PS ^ 2 - L.g₂ / 4)‖ = 16 := by
    rw [hκ PS hPS]
    exact (h3 ℂ_[2] W hIM h2n _).1 hx4
  have hklt : ∀ P ∈ S.erase PS, ‖ι (3 * L.weierstrassP P ^ 2 - L.g₂ / 4)‖ < 16 := by
    intro P hP
    obtain ⟨hne, hP⟩ := Finset.mem_erase.1 hP
    rw [hκ P hP]
    exact (h3 ℂ_[2] W hIM h2n _).2 (hxlt P hP hne)
  have hsum : ‖ι (∑ P ∈ S, (3 * L.weierstrassP P ^ 2 - L.g₂ / 4))‖ = 16 := by
    rw [map_sum, ← Finset.add_sum_erase S _ hPS]
    have hr := norm_sum_lt (S.erase PS) (fun P => ι (3 * L.weierstrassP P ^ 2 - L.g₂ / 4))
      (by norm_num : (0 : ℝ) < 16) hklt
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hk16]; exact hr.ne'), hk16]
    exact max_eq_left hr.le
  rw [h4 L α S hα hst hS] at hsum
  have h3n : ‖(3 : ℂ_[2])‖ = 1 := by
    have := norm_odd (m := 3) (by decide)
    simpa using this
  have h5n : ‖(5 : ℂ_[2])‖ = 1 := by
    have := norm_odd (m := 5) (by decide)
    simpa using this
  have h12 : ‖(12 : ℂ_[2])‖ = 4⁻¹ := by
    have e : (12 : ℂ_[2]) = 2 * 2 * 3 := by norm_num
    rw [e, norm_mul, norm_mul, h2n, h3n]
    norm_num
  have h20 : ‖(20 : ℂ_[2])‖ = 4⁻¹ := by
    have e : (20 : ℂ_[2]) = 2 * 2 * 5 := by norm_num
    rw [e, norm_mul, norm_mul, h2n, h5n]
    norm_num
  have hg : ‖Formalism.L2.Th1.A.g₂ W‖ ≤ 4 := by
    unfold Formalism.L2.Th1.A.g₂
    rw [norm_div, h12]
    have := norm_c₄_le W a1 a2 a3 a4
    rw [div_inv_eq_mul]
    linarith
  have hle : ‖ι ((α ^ 4 - 1) * L.g₂ / 20)‖ ≤ 1 := by
    rw [map_div₀, map_mul, map_sub, map_pow, map_one, map_ofNat, ← hU.1, hb, norm_div, norm_mul,
      h20, div_inv_eq_mul]
    have hu := norm_coe_unit_pow_four b hb1
    have h0 := norm_nonneg (((b : ℚ_[2]) : ℂ_[2]) ^ 4 - 1)
    have h0' := norm_nonneg (Formalism.L2.Th1.A.g₂ W)
    have : ‖((b : ℚ_[2]) : ℂ_[2]) ^ 4 - 1‖ * ‖Formalism.L2.Th1.A.g₂ W‖ ≤ 16⁻¹ * 4 :=
      mul_le_mul hu hg h0' (by norm_num)
    linarith
  rw [hsum] at hle
  norm_num at hle
end Formalism.L2.Th1.B.KKer
