-- Prove2me | solution 1 for GlobalTheory.SiegQ.sg_expansion_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:30:27.934189+00:00
-- url     : https://prove2.me/submissions/24cefb24-5985-44b3-8d25-88bae6bc01e7

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Theorems.hex_09.hex_e9.Thm_GlobalTheory_SiegQ_norm_qv_lt
import Theorems.hex_92.hex_cb.Thm_GlobalTheory_SiegQ_tc_zero
import Theorems.hex_9f.hex_cf.Thm_GlobalTheory_SiegQ_hasQ_tc
import Theorems.hex_72.hex_c0.Thm_GlobalTheory_SiegQ_cth_eq
import Theorems.hex_6b.hex_15.Thm_GlobalTheory_SiegQ_good_unitPart
import Theorems.hex_82.hex_51.Thm_GlobalTheory_SiegQ_unitPart_zero_ne
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_d1.hex_dd.Thm_GlobalTheory_Sieg_Model_ee_eq_one
import Theorems.hex_47.hex_57.Thm_GlobalTheory_Sieg_Model_ee_nat_mul
import Theorems.hex_bb.hex_54.Thm_GlobalTheory_Sieg_Model_ee_ne_zero
import Theorems.hex_14.hex_50.Thm_GlobalTheory_Sieg_Model_norm_ee


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open GlobalTheory.Sieg GlobalTheory.QFam Filter
open GlobalTheory GlobalTheory.SiegQ
variable {R : Subring ℂ}
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open Filter
variable {R : Subring ℂ}
namespace GlobalTheory.SiegQ
namespace _root_.GlobalTheory.SiegQ
theorem _root_.solution : ∀ (c M a : ℕ), 0 < M → a < M →
    ∃ k : ℤ, ∀ b : ℕ, _root_.GlobalTheory.Sieg.admitted c ![(a : ℚ) / M, (b : ℚ) / M] →
      ∃ A : ℕ → ℂ, _root_.GlobalTheory.QFam.HasQ M (fun τ => _root_.GlobalTheory.Sieg.sg c ![(a : ℚ) / M, (b : ℚ) / M] τ *
        _root_.GlobalTheory.Sieg.ee (-((k : ℂ) / M) * (τ : ℂ))) A ∧ A 0 ≠ 0 ∧
        (∀ n, A n ∈ IntermediateField.adjoin ℚ {_root_.GlobalTheory.Sieg.ee (1 / (M : ℂ))}) ∧
        (Nat.Coprime c M → ∀ n, A n ∈ Subring.closure {_root_.GlobalTheory.Sieg.ee (1 / (M : ℂ))}) ∧
        (b = 0 → ∀ n, ∃ z : ℤ, A n = z) := by
  intro c M a hM ha
  refine ⟨_root_.GlobalTheory.SiegQ.expo c M a, fun b hadm => ?_⟩
  obtain ⟨hc1, -, hnot⟩ := hadm
  have hc0 : 0 < c := by omega
  have hMℂ : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = _root_.GlobalTheory.Sieg.ee (1 / (M : ℂ)) := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v, v = _root_.GlobalTheory.Sieg.ee ((b : ℂ) / M) := ⟨_, rfl⟩
  have hvζ : v = ζ ^ b := by
    rw [hvdef, hζ, ← _root_.GlobalTheory.Sieg.Model.ee_nat_mul]
    congr 1
    ring
  have hvn : ‖v‖ = 1 := by
    rw [hvdef, _root_.GlobalTheory.Sieg.Model.norm_ee]
    simp
  have hv0 : v ≠ 0 := by
    rw [hvdef]
    exact _root_.GlobalTheory.Sieg.Model.ee_ne_zero _
  have hint : M ∣ c * a → ¬ ∃ n : ℤ, (n : ℚ) = (c : ℚ) * ((b : ℚ) / M) := by
    intro hdvd hex
    apply hnot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨⟨(t : ℤ), ?_⟩, hex⟩
    have hq : (c : ℚ) * a = t * M := by exact_mod_cast (by rw [ht, mul_comm] : c * a = t * M)
    push_cast
    rw [eq_comm, ← mul_div_assoc, div_eq_iff hMq, hq]
  have hv1 : M ∣ c * a → v ^ c ≠ 1 := by
    intro hdvd hvc
    apply hint hdvd
    have h := _root_.GlobalTheory.Sieg.Model.ee_eq_one (a := 0) (b := (c : ℚ) * ((b : ℚ) / M))
      UpperHalfPlane.I (by
        rw [← hvc, hvdef, ← _root_.GlobalTheory.Sieg.Model.ee_nat_mul]
        congr 1
        push_cast
        ring)
    exact h.2
  have hfun : (fun τ : ℍ => _root_.GlobalTheory.Sieg.sg c ![(a : ℚ) / M, (b : ℚ) / M] τ *
      _root_.GlobalTheory.Sieg.ee (-((_root_.GlobalTheory.SiegQ.expo c M a : ℂ) / M) * (τ : ℂ))) =
      fun τ => _root_.GlobalTheory.SiegQ.unitPart c M a v (_root_.GlobalTheory.SiegQ.qv M τ) := by
    funext τ
    obtain ⟨z, hzdef⟩ : ∃ z, z = _root_.GlobalTheory.SiegQ.qv M τ := ⟨_, rfl⟩
    rw [← hzdef]
    have hz : ‖z‖ < 1 := by
      rw [hzdef]
      exact _root_.GlobalTheory.SiegQ.norm_qv_lt hM τ
    have hz0 : z ≠ 0 := by
      rw [hzdef]
      exact Complex.exp_ne_zero _
    have e1 : _root_.GlobalTheory.Sieg.ee τ = z ^ M := by
      rw [hzdef, _root_.GlobalTheory.SiegQ.qv, ← Complex.exp_nat_mul, _root_.GlobalTheory.Sieg.ee]
      congr 1
      field_simp
    have e2 : _root_.GlobalTheory.Sieg.ee (_root_.GlobalTheory.Sieg.pt ![(a : ℚ) / M, (b : ℚ) / M] τ) =
        z ^ a * v := by
      rw [hzdef, _root_.GlobalTheory.SiegQ.qv, ← Complex.exp_nat_mul, hvdef, _root_.GlobalTheory.Sieg.ee,
        _root_.GlobalTheory.Sieg.ee, ← Complex.exp_add, _root_.GlobalTheory.Sieg.pt]
      congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      push_cast
      ring
    have e3 : _root_.GlobalTheory.Sieg.ee (-((_root_.GlobalTheory.SiegQ.expo c M a : ℂ) / M) * (τ : ℂ)) =
        z ^ (-_root_.GlobalTheory.SiegQ.expo c M a) := by
      rw [hzdef, _root_.GlobalTheory.SiegQ.qv, ← Complex.exp_int_mul, _root_.GlobalTheory.Sieg.ee]
      congr 1
      push_cast
      ring
    rw [_root_.GlobalTheory.Sieg.sg, e1, e2, e3, _root_.GlobalTheory.SiegQ.cth_eq hM ha hvn hz hz0,
      mul_comm (z ^ _root_.GlobalTheory.SiegQ.expo c M a), mul_assoc, ← zpow_add₀ hz0, add_neg_cancel,
      zpow_zero, mul_one]
  have hU := _root_.GlobalTheory.SiegQ.good_unitPart (R := ⊤) hc0 hM ha hvn
    (Subring.mem_top _) (Subring.mem_top _) (fun _ => Subring.mem_top _)
    (fun _ hd => ⟨hv1 hd, Subring.mem_top _⟩)
  refine ⟨_root_.GlobalTheory.SiegQ.tc (_root_.GlobalTheory.SiegQ.unitPart c M a v), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfun]
    exact _root_.GlobalTheory.SiegQ.hasQ_tc hU.1 hM
  · rw [_root_.GlobalTheory.SiegQ.tc_zero]
    exact _root_.GlobalTheory.SiegQ.unitPart_zero_ne hc0 hM ha hv0 hv1
  · intro n
    rw [← hζ]
    set K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    have hζK : ζ ∈ K := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)
    have hvK : v ∈ K := by
      rw [hvζ]
      exact pow_mem hζK b
    have hvK' : v⁻¹ ∈ K := K.inv_mem hvK
    have hcK : (1 - v ^ c)⁻¹ ∈ K := K.inv_mem (K.sub_mem K.one_mem (pow_mem hvK c))
    have h3K : (1 - v) ^ (c ^ 2) * (1 - v ^ c)⁻¹ ∈ K :=
      K.mul_mem (pow_mem (K.sub_mem K.one_mem hvK) (c ^ 2)) hcK
    have hK := _root_.GlobalTheory.SiegQ.good_unitPart (R := K.toSubalgebra.toSubring)
      hc0 hM ha hvn hvK hvK' (fun _ => h3K) (fun _ hd => ⟨hv1 hd, hcK⟩)
    exact hK.2 n
  · intro hcop n
    rw [← hζ]
    set S := Subring.closure ({ζ} : Set ℂ)
    have hζS : ζ ∈ S := Subring.subset_closure (Set.mem_singleton ζ)
    have hζ0 : ζ ≠ 0 := by
      rw [hζ]
      exact _root_.GlobalTheory.Sieg.Model.ee_ne_zero _
    have hζM : ζ ^ M = 1 := by
      rw [hζ, ← _root_.GlobalTheory.Sieg.Model.ee_nat_mul, show (M : ℂ) * (1 / M) = 1 by field_simp,
        _root_.GlobalTheory.Sieg.ee, mul_one, Complex.exp_two_pi_mul_I]
    have hζinv : ζ ^ (M - 1) = ζ⁻¹ :=
      (mul_eq_one_iff_eq_inv₀ hζ0).mp (by rw [← pow_succ, Nat.sub_add_cancel hM, hζM])
    have hvS : v ∈ S := by
      rw [hvζ]
      exact S.pow_mem hζS b
    have hvS' : v⁻¹ ∈ S := by
      rw [hvζ, ← inv_pow, ← hζinv]
      exact S.pow_mem (S.pow_mem hζS _) b
    have hvM : v ^ M = 1 := by rw [hvζ, ← pow_mul, mul_comm, pow_mul, hζM, one_pow]
    have h3 : a = 0 → (1 - v) ^ (c ^ 2) * (1 - v ^ c)⁻¹ ∈ S := by
      intro _
      by_cases hvc : v ^ c = 1
      · rw [hvc, sub_self, inv_zero, mul_zero]
        exact S.zero_mem
      · have hM1 : 1 < M := by
          by_contra h
          have hM1' : M = 1 := by omega
          apply hvc
          rw [hM1', pow_one] at hvM
          rw [hvM, one_pow]
        obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hM1
        have hvcm : (v ^ c) ^ m = v := by
          rw [← pow_mul, ← Nat.mod_add_div (c * m) M, pow_add, pow_mul, hvM, one_pow, mul_one, hm.2,
            pow_one]
        have key : 1 - v = (1 - v ^ c) * ∑ j ∈ Finset.range m, (v ^ c) ^ j := by
          rw [mul_neg_geom_sum, hvcm]
        have hne : (1 : ℂ) - v ^ c ≠ 0 := sub_ne_zero.mpr (Ne.symm hvc)
        have hc2 : c ^ 2 = (c ^ 2 - 1) + 1 := by
          have : 0 < c ^ 2 := by positivity
          omega
        have hval : (1 - v) ^ (c ^ 2) * (1 - v ^ c)⁻¹ =
            (1 - v) ^ (c ^ 2 - 1) * ∑ j ∈ Finset.range m, (v ^ c) ^ j := by
          rw [hc2, pow_succ, mul_assoc, Nat.add_sub_cancel]
          congr 1
          nth_rewrite 1 [key]
          rw [mul_right_comm, mul_inv_cancel₀ hne, one_mul]
        rw [hval]
        exact S.mul_mem (S.pow_mem (S.sub_mem S.one_mem hvS) _)
          (S.sum_mem fun j _ => S.pow_mem (S.pow_mem hvS c) j)
    have hS := _root_.GlobalTheory.SiegQ.good_unitPart (R := S) hc0 hM ha hvn hvS hvS' h3
      (fun ha0 hd => by
        exfalso
        have hMa : M ∣ a := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hd
        have := Nat.le_of_dvd ha0 hMa
        omega)
    exact hS.2 n
  · rintro rfl n
    have hv1' : v = 1 := by
      rw [hvdef]
      simp [_root_.GlobalTheory.Sieg.ee]
    have hZ := _root_.GlobalTheory.SiegQ.good_unitPart (R := (Int.castRingHom ℂ).range)
      hc0 hM ha hvn (by rw [hv1']; exact Subring.one_mem _)
      (by rw [hv1', inv_one]; exact Subring.one_mem _)
      (fun _ => by
        rw [hv1', sub_self, zero_pow (by positivity), zero_mul]
        exact Subring.zero_mem _)
      (fun _ hd => absurd (by rw [hv1', one_pow]) (hv1 hd))
    obtain ⟨t, ht⟩ := RingHom.mem_range.mp (hZ.2 n)
    exact ⟨t, by rw [← ht]; simp⟩
end _root_.GlobalTheory.SiegQ
end GlobalTheory.SiegQ
