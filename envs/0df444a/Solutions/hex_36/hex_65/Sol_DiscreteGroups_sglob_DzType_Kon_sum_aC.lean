-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Kon.sum_aC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:33:09.896807+00:00
-- url     : https://prove2.me/submissions/879c4596-b53b-434a-bcb4-6fdd33b91671

import Mathlib
import Definitions.hex_42.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsUnitIffCharpolyCoeffZeroNe
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_EqZeroOfNotPrimaryStatement
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvertibleEndInnerProductRootPowerSumMobiusStatement
import Definitions.hex_b1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobiStatement
import Definitions.hex_c0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyLinearEquiStatement
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePowStatement
import Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour
import Theorems.hex_05.hex_f8.Thm_DiscreteGroups_sglob_DzType_Kon_N_pos
import Theorems.hex_4d.hex_6b.Thm_DiscreteGroups_sglob_DzType_Kon_tor_finite
import Theorems.hex_8d.hex_21.Thm_DiscreteGroups_sglob_DzType_Kon_sum_pow_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {F : Type} [Field F] [Finite F]
namespace DiscreteGroups.sglob.DzType.Kon
theorem _root_.solution {n : ℕ} (hn : 0 < n) (θ : AlgebraicClosure F →* ℂ)
    (hθ : ∀ x y : AlgebraicClosure F, x ≠ 0 → y ≠ 0 → θ x = θ y → x = y) (h : AlgebraicClosure F → ℂ)
    {β : AlgebraicClosure F} (hβ : β ∈ tor F n) :
    ∑ l ∈ Finset.range (Nat.card F ^ n - 1), aC n θ h l * θ β ^ l = h β := by
  classical
  have hT := tor_finite (F := F) hn
  have hN : ((Nat.card F ^ n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (N_pos hn).ne'
  unfold aC
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ hT, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ β' ∈ hT.toFinset, ∑ l ∈ Finset.range (Nat.card F ^ n - 1),
      ((Nat.card F ^ n - 1 : ℕ) : ℂ)⁻¹ * (h β' * star (θ β' ^ l)) * θ β ^ l =
      ((Nat.card F ^ n - 1 : ℕ) : ℂ)⁻¹ * h β' * (if β = β' then ((Nat.card F ^ n - 1 : ℕ) : ℂ) else 0) := by
    intro β' hb'
    rw [← sum_pow_star hn θ hθ hβ ((Set.Finite.mem_toFinset hT).1 hb'), Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl e]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq hT.toFinset β, if_pos ((Set.Finite.mem_toFinset hT).2 hβ)]
  field_simp
end DiscreteGroups.sglob.DzType.Kon
