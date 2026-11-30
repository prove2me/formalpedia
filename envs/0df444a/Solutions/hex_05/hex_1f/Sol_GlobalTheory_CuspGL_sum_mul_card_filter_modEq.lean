-- Prove2me | solution 1 for GlobalTheory.CuspGL.sum_mul_card_filter_modEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T14:22:06.045465+00:00
-- url     : https://prove2.me/submissions/bc358bcc-54e8-4945-9c62-c4c222353c5e

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_2d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InnerProductRootPowerSumEqOfFrobeniusModEqStatement
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvertibleEndInnerProductRootPowerSumMobiusStatement
import Definitions.hex_dc.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvertibleEndInnerProductRootPowerSumEqTorusSumStatement
import Definitions.hex_e9.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_PrimitiveEndClassFunctionZeroOfCharpolyMassZeroStatement
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_EqZeroOfNotPrimaryStatement
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyLinearEqui
import Definitions.hex_b1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobiStatement
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_EqZeroOfFinsumMulStarPowEqZero
import Definitions.hex_ef.hex_53.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_PrimitiveClassFunctionExpansionRootSums
import Theorems.hex_ef.hex_f7.Thm_GlobalTheory_CuspGL_card_filter_mul_pow_modEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI
open GlobalTheory GlobalTheory.CuspGL
namespace GlobalTheory.CuspGL
theorem _root_.solution (q n l : ℕ) (hq : 1 < q) (hn : 0 < n) (A : ℕ → ℂ)
    (hA : ∀ k i : ℕ, k * q ^ i ≡ l [MOD (q ^ n - 1)] → A k = A l) :
    ∑ k ∈ Finset.range (q ^ n - 1),
      A k * (((Finset.range n).filter (fun i => k * q ^ i ≡ l [MOD (q ^ n - 1)])).card : ℂ) = n * A l := by
  have key : ∀ i ∈ Finset.range n, ∑ k ∈ Finset.range (q ^ n - 1),
      (if k * q ^ i ≡ l [MOD (q ^ n - 1)] then A k else 0) = A l := by
    intro i hi
    rw [← Finset.sum_filter]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp
      (card_filter_mul_pow_modEq q n i l hq hn (Finset.mem_range.mp hi).le)
    have hmem : k ∈ (Finset.range (q ^ n - 1)).filter (fun k => k * q ^ i ≡ l [MOD (q ^ n - 1)]) := by
      rw [hk]; exact Finset.mem_singleton_self k
    rw [hk, Finset.sum_singleton]
    exact hA k i (Finset.mem_filter.mp hmem).2
  calc ∑ k ∈ Finset.range (q ^ n - 1),
        A k * (((Finset.range n).filter (fun i => k * q ^ i ≡ l [MOD (q ^ n - 1)])).card : ℂ)
      = ∑ k ∈ Finset.range (q ^ n - 1), ∑ i ∈ Finset.range n,
          (if k * q ^ i ≡ l [MOD (q ^ n - 1)] then A k else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
    _ = ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (q ^ n - 1),
          (if k * q ^ i ≡ l [MOD (q ^ n - 1)] then A k else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, A l := Finset.sum_congr rfl key
    _ = n * A l := by simp
end GlobalTheory.CuspGL
