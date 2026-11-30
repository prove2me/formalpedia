-- Prove2me | Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge
-- name    : Lc_LiCriterion_HadamardBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:05:58.252606+00:00
-- url     : https://prove2.me/theorems/d78b9c82-d1e4-59a8-9441-d97a37e2760a
-- title:
--   Hadamard Bridge
-- statement:
--   Definitions and structural lemmas for Hadamard Bridge, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/HadamardBridge.lean

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_3b.hex_92.Def_Hadamard_General
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_4f.hex_74.Thm_Hadamard_OrderOne_mem_zerosBallFinset_of_entire_iff
import Theorems.hex_fa.hex_25.Thm_Hadamard_ZeroSetMultiplicity_zWithMultiplicity_mk
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_bb.hex_d8.Thm_LiCriterion_xi_zeros_are_nontrivial_zeros
import Theorems.hex_fc.hex_ae.Thm_XiZeros_xi_zeros_are_nontrivial_zeros
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
attribute [local simp] Hadamard.ZeroSetMultiplicity.zWithMultiplicity_mk
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


set_option autoImplicit false
open Complex
namespace LiCriterion
noncomputable def xiZeroSetMultiplicity : Hadamard.ZeroSetMultiplicity riemannXi where
  Zero := NontrivialZero
  z := fun ρ => ρ.val
  isZero := by
    intro ρ
    exact (xi_zeros_are_nontrivial_zeros (s := ρ.val)).2 ⟨ρ, rfl⟩
  mult := fun ρ => analyticOrderNatAt riemannXi ρ.val
  mult_pos := by
    intro ρ
    have hρ_zero : riemannXi ρ.val = 0 :=
      (xi_zeros_are_nontrivial_zeros (s := ρ.val)).2 ⟨ρ, rfl⟩
    have hxi_analytic : AnalyticOnNhd ℂ riemannXi Set.univ := by
      intro z _
      exact xi_entire.analyticAt z
    have h0_order_ne_top : analyticOrderAt riemannXi 0 ≠ ⊤ := by
      have h0_order_zero : analyticOrderAt riemannXi 0 = 0 := by
        exact (xi_entire.analyticAt 0).analyticOrderAt_eq_zero.2 (by
          unfold riemannXi
          norm_num)
      simp [h0_order_zero]
    have hρ_analytic : AnalyticAt ℂ riemannXi ρ.val := xi_entire.analyticAt ρ.val
    have hρ_order_ne_top : analyticOrderAt riemannXi ρ.val ≠ ⊤ :=
      AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
        (hf := hxi_analytic) (U := Set.univ) (x := 0) (y := ρ.val)
        isPreconnected_univ (by simp) (by simp) h0_order_ne_top
    have hρ_orderAt_ne_zero : analyticOrderAt riemannXi ρ.val ≠ 0 :=
      (hρ_analytic.analyticOrderAt_ne_zero).2 hρ_zero
    have hρ_orderNat_ne_zero : analyticOrderNatAt riemannXi ρ.val ≠ 0 := by
      intro hzero
      exact hρ_orderAt_ne_zero
        (by simpa [hzero] using (Nat.cast_analyticOrderNatAt hρ_order_ne_top).symm)
    exact Nat.pos_of_ne_zero hρ_orderNat_ne_zero
noncomputable instance : Countable xiZeroSetMultiplicity.Zero := by
  simpa [xiZeroSetMultiplicity] using (inferInstance : Countable NontrivialZero)
noncomputable def xiMultiplicityE1Prod (s : ℂ) : ℂ :=
  xiZeroSetMultiplicity.canonicalProductZeroSetMultiplicity s
end LiCriterion


