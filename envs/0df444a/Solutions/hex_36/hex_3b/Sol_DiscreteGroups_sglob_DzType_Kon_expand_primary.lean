-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Kon.expand_primary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:42:02.072389+00:00
-- url     : https://prove2.me/submissions/e3eca2ff-e8b0-431a-9dd6-eafa0b90562e

import Mathlib
import Definitions.hex_42.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsUnitIffCharpolyCoeffZeroNe
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_EqZeroOfNotPrimaryStatement
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvertibleEndInnerProductRootPowerSumMobiusStatement
import Definitions.hex_b1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobiStatement
import Definitions.hex_c0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyLinearEquiStatement
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePowStatement
import Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour
import Theorems.hex_36.hex_65.Thm_DiscreteGroups_sglob_DzType_Kon_sum_aC
import Theorems.hex_08.hex_50.Thm_DiscreteGroups_sglob_DzType_Kon_hT_pow_card
import Theorems.hex_8c.hex_55.Thm_DiscreteGroups_sglob_DzType_Kon_pow_mem_tor
import Theorems.hex_33.hex_3c.Thm_GlobalTheory_CuspGL_minpoly_natDegree_dvd_iff_pow
import Theorems.hex_50.hex_a3.Thm_GlobalTheory_T_frobeniusTorus_minpoly_degree_rootPowerSum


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
    (hθ : ∀ x y : AlgebraicClosure F, x ≠ 0 → y ≠ 0 → θ x = θ y → x = y) (ψ : F → ℂ)
    (P f : F[X]) (m : ℕ) (hf : f.Monic) (hirr : Irreducible f) (hm : 0 < m) (hP : P = f ^ m)
    (hdeg : P.natDegree = n) (h0 : P.coeff 0 ≠ 0) :
    (n : ℂ) * ψ (-P.nextCoeff) =
      ∑ l ∈ Finset.range (Nat.card F ^ n - 1), aC n θ (hT n ψ) l * rootSum θ l P := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) f
    (degree_pos_of_irreducible hirr).ne'
  have hmin : f = minpoly F α := minpoly.eq_of_irreducible_of_monic hirr hα hf
  have hd : f.natDegree * m = n := by rw [← hdeg, hP, hf.natDegree_pow, mul_comm]
  have hdpos : 0 < f.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr)
  have hmq : n / f.natDegree = m := by rw [← hd, Nat.mul_div_cancel_left _ hdpos]
  have hf0 : f.coeff 0 ≠ 0 := by
    intro hc; apply h0
    rw [hP, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hc, zero_pow hm.ne']
  have hα0 : α ≠ 0 := by
    rintro rfl; apply hf0; rwa [aeval_def, eval₂_at_zero, map_eq_zero_iff _ (algebraMap F _).injective] at hα
  have hαt : α ∈ tor F n := by
    have h1 : α ^ Nat.card F ^ n = α :=
      (minpoly_natDegree_dvd_iff_pow α n).1 (by rw [← hmin, ← hd]; exact Dvd.intro m rfl)
    show α ^ (Nat.card F ^ n - 1) = 1
    have h2 : α ^ (Nat.card F ^ n - 1) * α = α * 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow n (Nat.card F) Nat.card_pos), h1, mul_one]
    exact mul_left_cancel₀ hα0 (by rw [mul_comm] at h2; exact h2)
  have hPα : P = minpoly F α ^ (n / (minpoly F α).natDegree) := by rw [← hmin, hmq, hP]
  have hr := (GlobalTheory.T.frobeniusTorus_minpoly_degree_rootPowerSum F θ n hn α hαt).2.2
  have hnc : ψ (-P.nextCoeff) = hT n ψ α := by unfold hT; rw [← hPα]
  rw [hnc, hPα]
  simp_rw [hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ i ∈ Finset.range n, ∑ l ∈ Finset.range (Nat.card F ^ n - 1),
      aC n θ (hT n ψ) l * θ (α ^ Nat.card F ^ i) ^ l = hT n ψ α := by
    intro i _
    rw [sum_aC hn θ hθ _ (pow_mem_tor hαt _), hT_pow_card]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
end DiscreteGroups.sglob.DzType.Kon
