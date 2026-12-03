-- Prove2me | solution 1 for GlobalTheory.FrobInj.sat
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T09:12:46.373161+00:00
-- url     : https://prove2.me/submissions/f40f7b8d-92a3-43f7-a6dc-aa1c54d7e2fe

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_46.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadic
import Definitions.hex_6b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfIsDomainAndAinfInvPInjective
import Definitions.hex_c2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineXiPowSaturatedQuotientCompleteStatement
import Definitions.hex_19.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsFieldStatement
import Definitions.hex_04.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCanonicalAcrisToBdRPlusStatement
import Definitions.hex_16.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApproxStatement
import Definitions.hex_a9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjectiveStatement
import Definitions.hex_62.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInjectiveBcrisToBdRStatement
import Definitions.hex_59.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisMembershipSpanIffStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanPairPowSucc
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.FrobInj
variable {R : Type} [CommRing R] (p w : R)
variable {p w} (hp : ∀ x : R, p * x = 0 → x = 0) (hw : ∀ b : R, p ∣ w * b → p ∣ b)
include hp hw
theorem solution (k : ℕ) (x : R) (hx : p * x ∈ Ideal.span {p, w} ^ (k + 1)) : x ∈ Ideal.span {p, w} ^ k := by
  set I : Ideal R := Ideal.span {p, w} with hI
  have hI' : I = Ideal.span {p} ⊔ Ideal.span {w} := by
    rw [hI, Ideal.span_insert]
  have hwI : w ∈ I := Ideal.subset_span (by simp)
  have key : ∀ n : ℕ, I ^ (n + 1) ≤ Ideal.span {p} * I ^ n ⊔ Ideal.span {w ^ (n + 1)} := by
    intro n
    induction n with
    | zero =>
      rw [zero_add, pow_one, pow_zero, mul_one, pow_one, hI']
    | succ n ih =>
      have e : I ^ (n + 1 + 1) = I ^ (n + 1) * Ideal.span {p} ⊔ I ^ (n + 1) * Ideal.span {w} := by
        rw [← Ideal.mul_sup, ← hI']
        exact pow_succ _ _
      rw [e]
      refine sup_le ?_ ?_
      · calc I ^ (n + 1) * Ideal.span {p} = Ideal.span {p} * I ^ (n + 1) := mul_comm _ _
          _ ≤ Ideal.span {p} * I ^ (n + 1) ⊔ Ideal.span {w ^ (n + 1 + 1)} := le_sup_left
      · calc I ^ (n + 1) * Ideal.span {w}
            ≤ (Ideal.span {p} * I ^ n ⊔ Ideal.span {w ^ (n + 1)}) * Ideal.span {w} :=
              Ideal.mul_mono_left ih
          _ = Ideal.span {p} * I ^ n * Ideal.span {w} ⊔ Ideal.span {w ^ (n + 1)} * Ideal.span {w} :=
              Ideal.sup_mul _ _ _
          _ ≤ Ideal.span {p} * I ^ (n + 1) ⊔ Ideal.span {w ^ (n + 1 + 1)} := by
              refine sup_le_sup ?_ ?_
              · calc Ideal.span {p} * I ^ n * Ideal.span {w}
                    ≤ Ideal.span {p} * I ^ n * I := Ideal.mul_mono_right (by rw [hI']; exact le_sup_right)
                  _ = Ideal.span {p} * I ^ (n + 1) := by rw [mul_assoc, ← pow_succ]
              · rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ]
  have hdiv : ∀ m : ℕ, ∀ c : R, p ∣ w ^ m * c → p ∣ c := by
    intro m
    induction m with
    | zero => intro c h; simpa using h
    | succ m ih =>
      intro c h
      apply ih
      apply hw
      rw [← mul_assoc, ← pow_succ']
      exact h
  have hx' := key k hx
  rw [Submodule.mem_sup] at hx'
  obtain ⟨y, hy, z, hz, hyz⟩ := hx'
  obtain ⟨y', hy', rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hd : p ∣ a * w ^ (k + 1) := by
    refine ⟨x - y', ?_⟩
    rw [mul_sub]; linear_combination hyz
  have hd' : p ∣ a := by
    apply hdiv (k + 1) a
    rwa [mul_comm] at hd
  obtain ⟨a', rfl⟩ := hd'
  have h0 := hp (x - y' - a' * w ^ (k + 1)) (by linear_combination (-1 : R) * hyz)
  have : x = y' + a' * w ^ (k + 1) := by linear_combination h0
  rw [this]
  refine (I ^ k).add_mem hy' ?_
  refine Ideal.mul_mem_left _ _ ?_
  exact Ideal.pow_le_pow_right (Nat.le_succ k) (Ideal.pow_mem_pow hwI _)
