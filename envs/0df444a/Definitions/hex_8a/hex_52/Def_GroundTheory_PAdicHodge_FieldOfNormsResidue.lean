-- Prove2me | Definitions.hex_8a.hex_52.Def_GroundTheory_PAdicHodge_FieldOfNormsResidue
-- name    : GroundTheory_PAdicHodge_FieldOfNormsResidue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T14:57:25.573499+00:00
-- url     : https://prove2.me/theorems/8a52c2e7-4be1-5ad5-ba9e-aaab7acbb72d
-- title:
--   Field Of Norms Residue
-- statement:
--   Definitions and structural lemmas for Field Of Norms Residue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsResidue.lean

import Mathlib
import Definitions.hex_52.hex_92.Def_GroundTheory_PAdicHodge_FieldOfNorms
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_cb.hex_b4.Thm_GroundTheory_PAdicHodge_APFData_isTowerFor
import Theorems.hex_13.hex_ec.Thm_GroundTheory_PAdicHodge_FieldOfNorms_equivFam_one
import Theorems.hex_cc.hex_d8.Thm_GroundTheory_PAdicHodge_FieldOfNorms_equivFam_val
import Theorems.hex_ee.hex_5b.Thm_GroundTheory_PAdicHodge_FieldOfNorms_mul_val
import Theorems.hex_39.hex_5b.Thm_GroundTheory_PAdicHodge_Moves_pow
import Theorems.hex_a0.hex_56.Thm_GroundTheory_PAdicHodge_NormTower_Fam_mul_val
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_e2.hex_d0.Thm_GroundTheory_PAdicHodge_NormTower_Fam_toFam_add
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_39.hex_e8.Thm_GroundTheory_PAdicHodge_NormTower_N_mem
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_41.hex_56.Thm_GroundTheory_PAdicHodge_NormTower_nrm_N_le_one
import Theorems.hex_b1.hex_09.Thm_GroundTheory_PAdicHodge_NormTower_nrm_N_sub_pow_le
import Theorems.hex_ec.hex_e2.Thm_GroundTheory_PAdicHodge_continuous_nrm
import Theorems.hex_c0.hex_5c.Thm_GroundTheory_PAdicHodge_mem_integer_iff_nrm_le_one
import Theorems.hex_10.hex_bb.Thm_GroundTheory_PAdicHodge_nrm_add_le_max
import Theorems.hex_00.hex_bf.Thm_GroundTheory_PAdicHodge_nrm_add_pow_prime_pow_sub_le
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_18.hex_32.Thm_GroundTheory_PAdicHodge_nrm_le_nrm_iff
import Theorems.hex_60.hex_ef.Thm_GroundTheory_PAdicHodge_nrm_le_one_of_pow
import Theorems.hex_16.hex_84.Thm_GroundTheory_PAdicHodge_nrm_mul
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_89.hex_44.Thm_GroundTheory_PAdicHodge_nrm_nonneg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_df.hex_94.Thm_GroundTheory_PAdicHodge_nrm_pow
import Theorems.hex_ee.hex_02.Thm_GroundTheory_PAdicHodge_nrm_pow_sub_pow_le
import Theorems.hex_fb.hex_e6.Thm_GroundTheory_PAdicHodge_nrm_sub_comm
import Theorems.hex_87.hex_c9.Thm_GroundTheory_PAdicHodge_nrm_sub_le_max
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_e0.hex_f8.Thm_GroundTheory_PAdicHodge_valuation_le_iff_nrm_le
import Theorems.hex_9f.hex_c6.Thm_P2M_GroundTheory_PAdicHodge_NormTower___lt_one_de857b87b125
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField IsLocalRing
section Tower
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] {p : ℕ}
theorem exists_pow_sub_lt_one (F : IntermediateField K Ω) [FiniteDimensional K F] (hp : p.Prime)
    (hp1 : nrm K (p : Ω) < 1) {y : Ω} (hy : y ∈ F) (hy1 : nrm K y ≤ 1) (j : ℕ) :
    ∃ b ∈ F, nrm K b ≤ 1 ∧ nrm K (b ^ (p ^ j) - y) < 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hres : ∀ z : 𝒪[F], residue 𝒪[F] z = 0 ↔ nrm K ((z : F) : Ω) < 1 := by
    intro z
    rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    rw [← map_one (valuation F), ← not_le, ← not_le, valuation_le_iff_nrm_le]
    simp
  haveI : CharP 𝓀[F] p := by
    refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
    have := (hres (p : 𝒪[F])).mpr (by simpa using hp1)
    simpa using this
  haveI : Finite 𝓀[F] := inferInstance
  obtain ⟨z, rfl⟩ : ∃ z : F, (z : Ω) = y := ⟨⟨y, hy⟩, rfl⟩
  have hz : z ∈ 𝒪[F] := (mem_integer_iff_nrm_le_one F z).mpr hy1
  obtain ⟨β, hβ⟩ := ((surjective_frobenius 𝓀[F] p).iterate j) (residue 𝒪[F] ⟨z, hz⟩)
  obtain ⟨b, rfl⟩ := residue_surjective β
  refine ⟨((b : F) : Ω), (b : F).2, (mem_integer_iff_nrm_le_one F _).mp b.2, ?_⟩
  rw [iterate_frobenius, ← map_pow, ← sub_eq_zero, ← map_sub] at hβ
  have := (hres _).mp hβ
  simpa using this
namespace NormTower
variable (t : NormTower K Ω p)
theorem exists_nrm_sub_lt_one (n : ℕ) {z : Ω} (hz : z ∈ t.intSet (n + 1)) :
    ∃ w ∈ t.intSet n, nrm K (z - w) < 1 := by
  haveI := t.finiteDimensional n
  set d := p ^ t.k n
  obtain ⟨w, hw, hw1, hwN⟩ := exists_pow_sub_lt_one (t.E n) t.prime t.nrm_p_lt_one
    (t.N_mem n hz.1) (t.nrm_N_le_one n hz.2) (t.k n)
  refine ⟨w, ⟨hw, hw1⟩, ?_⟩

  have h1 : nrm K (z ^ d - w ^ d) < 1 := by
    have e : z ^ d - w ^ d = (z ^ d - t.N n z) + -(w ^ d - t.N n z) := by ring
    rw [e]
    refine lt_of_le_of_lt (nrm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [nrm_sub_comm]; exact (t.nrm_N_sub_pow_le n hz.1 hz.2).trans_lt t.c_lt_one
    · rw [nrm_neg]; exact hwN
  have h2 : nrm K ((z - w) ^ d - (z ^ d - w ^ d)) < 1 := by
    have hm1 : nrm K (-w) ≤ 1 := by rw [nrm_neg]; exact hw1
    have h3 := nrm_add_pow_prime_pow_sub_le t.prime hz.2 hm1 (t.k n)
    have e : (z - w) ^ d - (z ^ d - w ^ d) =
        ((z + -w) ^ d - z ^ d - (-w) ^ d) + ((-w) ^ d + w ^ d) := by
      rw [sub_eq_add_neg z w]; ring
    rw [e]
    refine lt_of_le_of_lt (nrm_add_le_max _ _) (max_lt (h3.trans_lt t.nrm_p_lt_one) ?_)

    rcases t.prime.eq_two_or_odd' with hp2 | hodd
    · rcases Nat.eq_zero_or_pos (t.k n) with hk | hk
      · simp only [d, hk, pow_zero, pow_one, neg_add_cancel, nrm_zero]; exact one_pos
      · have hev : Even d := by
          simp only [d, hp2]
          exact (Nat.even_pow.mpr ⟨even_two, hk.ne'⟩)
        rw [hev.neg_pow, ← two_mul, nrm_mul]
        have h2' : nrm K (2 : Ω) < 1 := by
          have := t.nrm_p_lt_one; rw [hp2] at this; exact_mod_cast this
        calc nrm K (2 : Ω) * nrm K (w ^ d) ≤ nrm K (2 : Ω) * 1 :=
              mul_le_mul_of_nonneg_left (nrm_le_one_of_pow hw1 _) (nrm_nonneg _)
          _ < 1 := by rw [mul_one]; exact h2'
    · have hodd' : Odd d := hodd.pow
      rw [hodd'.neg_pow, neg_add_cancel, nrm_zero]; exact one_pos
  have h4 : nrm K ((z - w) ^ d) < 1 := by
    have e : (z - w) ^ d = ((z - w) ^ d - (z ^ d - w ^ d)) + (z ^ d - w ^ d) := by ring
    rw [e]
    exact lt_of_le_of_lt (nrm_add_le_max _ _) (max_lt h2 h1)
  rw [nrm_pow] at h4
  exact (pow_lt_one_iff_of_nonneg (nrm_nonneg _) (pow_pos t.prime.pos _).ne').mp h4
theorem exists_nrm_sub_lt_one_zero (n : ℕ) {z : Ω} (hz : z ∈ t.intSet n) :
    ∃ w ∈ t.intSet 0, nrm K (z - w) < 1 := by
  induction n generalizing z with
  | zero => exact ⟨z, hz, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hzw⟩ := t.exists_nrm_sub_lt_one n hz
    obtain ⟨w', hw', hww'⟩ := ih hw
    refine ⟨w', hw', ?_⟩
    have e : z - w' = (z - w) + (w - w') := by ring
    rw [e]
    exact lt_of_le_of_lt (nrm_add_le_max _ _) (max_lt hzw hww')
theorem nrm_le_value_of_lt_one (n : ℕ) {y : Ω} (hy : y ∈ t.E n) (h : nrm K y < 1) :
    nrm K y ≤ t.value n := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [nrm_zero]; exact (t.value_pos n).le
  obtain ⟨j, hj⟩ := t.value_zpow n y hy hy0
  rw [hj] at h ⊢
  have hj1 : 1 ≤ j := by
    by_contra hcon
    push Not at hcon
    have : 1 ≤ t.value n ^ j :=
      one_le_zpow_of_nonpos₀ (t.value_pos n) (t.value_lt_one n).le (by omega)
    linarith
  calc t.value n ^ j ≤ t.value n ^ (1 : ℤ) :=
        zpow_le_zpow_right_of_le_one₀ (t.value_pos n) (t.value_lt_one n).le hj1
    _ = t.value n := zpow_one _
theorem exists_plus_nrm_sub_lt_one {y : Ω} (hy : y ∈ t.intSet 0) :
    ∃ x : t.Plus, nrm K (x.1 0 - y) < 1 := by

  let C : ℕ → Set Ω := fun n ↦ {z | nrm K (z ^ t.D 0 n - y) ≤ t.value n}
  have hcl : ∀ n, IsClosed (C n) := fun n ↦
    isClosed_le ((continuous_nrm K Ω).comp ((continuous_pow _).sub continuous_const))
      continuous_const
  have hne : ∀ n, (t.intSet n ∩ C n).Nonempty := by
    intro n
    haveI := t.finiteDimensional 0
    have hD : ∃ j, t.D 0 n = p ^ j := ⟨∑ m ∈ Finset.range n, t.k (0 + m), by
      rw [D, Finset.prod_pow_eq_pow_sum]⟩
    obtain ⟨j, hj⟩ := hD
    obtain ⟨b, hb, hb1, hby⟩ := exists_pow_sub_lt_one (t.E 0) t.prime t.nrm_p_lt_one hy.1 hy.2 j
    refine ⟨b, ⟨t.E_mono (Nat.zero_le n) hb, hb1⟩, ?_⟩
    show nrm K (b ^ t.D 0 n - y) ≤ t.value n
    rw [hj]
    have hmem : b ^ p ^ j - y ∈ t.E n :=
      sub_mem (pow_mem (t.E_mono (Nat.zero_le n) hb) _) (t.E_mono (Nat.zero_le n) hy.1)
    exact t.nrm_le_value_of_lt_one n hmem hby
  have hN : ∀ n, ∀ z ∈ t.intSet (n + 1) ∩ C (n + 1), t.N n z ∈ C n := by
    intro n z hz
    obtain ⟨⟨hzE, hz1⟩, hzy⟩ := hz
    change nrm K (z ^ t.D 0 (n + 1) - y) ≤ t.value (n + 1) at hzy
    show nrm K (t.N n z ^ t.D 0 n - y) ≤ t.value n
    have hD : t.D 0 (n + 1) = t.D 0 n * p ^ t.k n := by rw [D_succ, zero_add]
    have h1 : nrm K (t.N n z ^ t.D 0 n - z ^ t.D 0 (n + 1)) ≤ t.c := by
      rw [hD, pow_mul']
      exact (nrm_pow_sub_pow_le (t.nrm_N_le_one n hz1) (nrm_le_one_of_pow hz1 _) _).trans
        (t.nrm_N_sub_pow_le n hzE hz1)
    have h2 : nrm K (t.N n z ^ t.D 0 n - y) < 1 := by
      have e : t.N n z ^ t.D 0 n - y =
          (t.N n z ^ t.D 0 n - z ^ t.D 0 (n + 1)) + (z ^ t.D 0 (n + 1) - y) := by ring
      rw [e]
      exact lt_of_le_of_lt (nrm_add_le_max _ _)
        (max_lt (h1.trans_lt t.c_lt_one) (hzy.trans_lt (t.value_lt_one _)))
    exact t.nrm_le_value_of_lt_one n
      (sub_mem (pow_mem (t.N_mem n hzE) _) (t.E_mono (Nat.zero_le n) hy.1)) h2
  obtain ⟨z, hz, hzC⟩ := t.exists_intFam_mem hcl hne hN
  refine ⟨⟨z, hz⟩, ?_⟩
  have := hzC 0
  change nrm K (z 0 ^ t.D 0 0 - y) ≤ t.value 0 at this
  have hD : t.D 0 0 = 1 := by simp [D]
  rw [hD, pow_one] at this
  exact this.trans_lt (t.value_lt_one 0)
end NormTower
end Tower
section FieldOfNorms
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
  {L : IntermediateField K Ω} [IsGalois K L]
  [hsapf : Fact (IsStrictlyAPF K Ω L)] [hinf : Fact (¬ FiniteDimensional K L)]
namespace FieldOfNorms
instance isLocalRing_integer_L : IsLocalRing 𝒪[L] :=
  inferInstanceAs (IsLocalRing (valuation L).valuationSubring)
theorem mem_integer_L_iff (z : L) : z ∈ 𝒪[L] ↔ nrm K (z : Ω) ≤ 1 := by
  rw [Valuation.mem_integer_iff, ← map_one (valuation L), ← (valuation L).vle_iff_le,
    ← IntermediateField.coe_vle_coe_iff, ← nrm_le_nrm_iff (K := K)]
  simp
theorem mem_maximalIdeal_L_iff (z : 𝒪[L]) : z ∈ maximalIdeal 𝒪[L] ↔ nrm K ((z : L) : Ω) < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one,
    ← map_one (valuation L), ← not_le, ← not_le, ← (valuation L).vle_iff_le,
    ← IntermediateField.coe_vle_coe_iff, ← nrm_le_nrm_iff (K := K)]
  simp
theorem mem_integer_iff (x : FieldOfNorms K Ω L) : x ∈ 𝒪[FieldOfNorms K Ω L] ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, ← map_one (valuation _), ← (valuation _).vle_iff_le,
    vle_iff_norm_le, norm_one]
theorem mem_maximalIdeal_iff (x : 𝒪[FieldOfNorms K Ω L]) :
    x ∈ maximalIdeal 𝒪[FieldOfNorms K Ω L] ↔ ‖(x : FieldOfNorms K Ω L)‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one,
    ← map_one (valuation _), ← not_le, ← not_le, ← (valuation _).vle_iff_le, vle_iff_norm_le,
    norm_one]
abbrev E₀ : FinSub K Ω L := (isTowerFor (L := L)).finSub 0
def toL (x : FieldOfNorms K Ω L) : L := ⟨x.1 E₀, E₀.2.1 (x.2.1 E₀)⟩
theorem nrm_toL (x : FieldOfNorms K Ω L) : nrm K ((toL x : L) : Ω) = ‖x‖ := rfl
theorem toL_mem (x : 𝒪[FieldOfNorms K Ω L]) : toL (x : FieldOfNorms K Ω L) ∈ 𝒪[L] := by
  rw [mem_integer_L_iff, nrm_toL, ← mem_integer_iff]; exact x.2
def toPlus (x : 𝒪[FieldOfNorms K Ω L]) : (tower K Ω L).Plus :=
  ⟨(equivFam K Ω L x).1, NormTower.Fam.isIntFam_of_nrm_le (by
    have := (mem_integer_iff _).mp x.2
    rw [norm_def, NormTower.Fam.norm_def] at this
    exact this)⟩
theorem equivFam_eq_toPlus (x : 𝒪[FieldOfNorms K Ω L]) :
    equivFam K Ω L (x : FieldOfNorms K Ω L) = (toPlus x).toFam := rfl
theorem add_val_cong (x y : 𝒪[FieldOfNorms K Ω L]) :
    nrm K (((x : FieldOfNorms K Ω L) + y).1 E₀ - (x.1.1 E₀ + y.1.1 E₀)) < 1 := by
  have h : equivFam K Ω L ((x : FieldOfNorms K Ω L) + y) = (toPlus x + toPlus y).toFam := by
    rw [equivFam_add, equivFam_eq_toPlus, equivFam_eq_toPlus, NormTower.Fam.toFam_add]
  have h2 := NormTower.Plus.add_cong (toPlus x) (toPlus y) 0
  have e : ((x : FieldOfNorms K Ω L) + y).1 E₀ = (toPlus x + toPlus y).1 0 := by
    rw [← equivFam_val, h]; rfl
  rw [e]
  exact h2.trans_lt (tower K Ω L).ρ_lt_one
def reduction : 𝒪[FieldOfNorms K Ω L] →+* 𝓀[L] where
  toFun x := residue 𝒪[L] ⟨toL (x : FieldOfNorms K Ω L), toL_mem x⟩
  map_one' := by
    rw [← map_one (residue 𝒪[L])]
    congr 1
    refine Subtype.ext (Subtype.ext ?_)
    show (1 : FieldOfNorms K Ω L).1 E₀ = 1
    rw [← equivFam_val, equivFam_one, NormTower.Fam.one_val]
  map_mul' x y := by
    rw [← map_mul]
    congr 1
    refine Subtype.ext (Subtype.ext ?_)
    show ((x : FieldOfNorms K Ω L) * y).1 E₀ = x.1.1 E₀ * y.1.1 E₀
    exact mul_val _ _ _
  map_zero' := by
    rw [← map_zero (residue 𝒪[L])]
    congr 1
    refine Subtype.ext (Subtype.ext ?_)
    show (0 : FieldOfNorms K Ω L).1 E₀ = 0
    rw [← equivFam_val, equivFam_zero, NormTower.Fam.zero_val]
  map_add' x y := by
    rw [← map_add, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal_L_iff]
    exact add_val_cong x y
theorem reduction_eq_zero_iff (x : 𝒪[FieldOfNorms K Ω L]) :
    reduction (K := K) (Ω := Ω) (L := L) x = 0 ↔ x ∈ maximalIdeal 𝒪[FieldOfNorms K Ω L] := by
  show residue 𝒪[L] ⟨toL (x : FieldOfNorms K Ω L), toL_mem x⟩ = 0 ↔ _
  rw [residue_eq_zero_iff, mem_maximalIdeal_L_iff, mem_maximalIdeal_iff]
  rfl
theorem reduction_surjective : Function.Surjective (reduction (K := K) (Ω := Ω) (L := L)) := by
  intro r
  obtain ⟨⟨z, hz⟩, rfl⟩ := residue_surjective r
  have hz1 := (mem_integer_L_iff z).mp hz
  obtain ⟨n, hn⟩ := (isTowerFor (L := L)).exists_mem (z : Ω) z.2
  obtain ⟨w, hw, hzw⟩ := (tower K Ω L).exists_nrm_sub_lt_one_zero n ⟨hn, hz1⟩
  obtain ⟨a, ha⟩ := (tower K Ω L).exists_plus_nrm_sub_lt_one hw
  let x : FieldOfNorms K Ω L := (equivFam K Ω L).symm a.toFam
  have hx : equivFam K Ω L x = a.toFam := (equivFam K Ω L).apply_symm_apply _
  have hxval : x.1 E₀ = a.1 0 := by
    rw [← equivFam_val, hx]; rfl
  have hxint : x ∈ 𝒪[FieldOfNorms K Ω L] := by
    rw [mem_integer_iff, norm_def, hx, NormTower.Fam.norm_def]; exact a.nrm_le 0
  refine ⟨⟨x, hxint⟩, ?_⟩
  show residue 𝒪[L] _ = residue 𝒪[L] _
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal_L_iff]
  show nrm K (x.1 E₀ - (z : Ω)) < 1
  rw [hxval]
  have e : a.1 0 - (z : Ω) = (a.1 0 - w) - ((z : Ω) - w) := by ring
  rw [e]
  exact lt_of_le_of_lt (nrm_sub_le_max _ _) (max_lt ha hzw)
theorem ker_reduction : RingHom.ker (reduction (K := K) (Ω := Ω) (L := L)) =
    maximalIdeal 𝒪[FieldOfNorms K Ω L] := by
  ext x; rw [RingHom.mem_ker, reduction_eq_zero_iff]
def residueFieldEquiv : 𝓀[FieldOfNorms K Ω L] ≃+* 𝓀[L] :=
  (Ideal.quotEquivOfEq ker_reduction.symm).trans
    (RingHom.quotientKerEquivOfSurjective reduction_surjective)
end FieldOfNorms
end FieldOfNorms
end GroundTheory.PAdicHodge


