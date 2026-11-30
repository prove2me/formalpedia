-- Prove2me | Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T05:35:45.396032+00:00
-- url     : https://prove2.me/theorems/f4eb3e4c-473a-479e-99e7-8f8cb209d52a
-- title:
--   Exists Cyclotomic
-- statement:
--   Definitions and structural lemmas for Exists Cyclotomic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomic.lean

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_38.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_12.hex_5b.Thm_GlobalTheory_PsiLemmaCompare_gam_const
import Theorems.hex_88.hex_f5.Thm_GlobalTheory_PsiShiftProof_opp_add
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_PsiShiftProof_opp_dvd
import Theorems.hex_4c.hex_02.Thm_GlobalTheory_PsiShiftProof_opp_mul
import Theorems.hex_d0.hex_99.Thm_GlobalTheory_PsiShiftProof_opp_nat
import Theorems.hex_d4.hex_4c.Thm_GlobalTheory_exists_isPrimitiveRoot_sub_isUnit_of_dvd_sub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CycRing
open scoped LaurentSeries PowerSeries
open PowerSeries GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare GlobalTheory.PsiShiftProof
section General
variable {k : Type} [Field k]
def sb (f : k⟦X⟧) (h : X ∣ f) : k⟦X⟧ →ₐ[k] k⟦X⟧ :=
  substAlgHom (HasSubst.of_constantCoeff_zero' (X_dvd_iff.1 h))
end General
section Roots
variable (l : ℕ) [hl : Fact l.Prime]
def mu : Finset ℤ_[l] := Polynomial.nthRootsFinset (l - 1) 1
variable {l}
theorem pred_pos : 0 < l - 1 := by have := hl.out.two_le; omega
theorem mem_mu {z : ℤ_[l]} : z ∈ mu l ↔ z ^ (l - 1) = 1 := Polynomial.mem_nthRootsFinset pred_pos _
theorem exists_root : ∃ ω : ℤ_[l], IsPrimitiveRoot ω (l - 1) ∧
    ∀ i j : ℕ, i < l - 1 → j < l - 1 → i ≠ j → IsUnit (ω ^ i - ω ^ j) :=
  exists_isPrimitiveRoot_sub_isUnit_of_dvd_sub_one hl.out PadicInt.irreducible_p.not_isUnit _ dvd_rfl
theorem image_mu : (mu l).image PadicInt.zmodRepr = (Finset.range l).erase 0 ∧
    Set.InjOn PadicInt.zmodRepr (mu l : Set ℤ_[l]) := by
  obtain ⟨ω, hω, hu⟩ := exists_root (l := l)
  haveI : NeZero (l - 1) := ⟨pred_pos.ne'⟩
  have inj : Set.InjOn PadicInt.zmodRepr (mu l : Set ℤ_[l]) := by
    intro x hx y hy e
    obtain ⟨i, hi, rfl⟩ := hω.eq_pow_of_pow_eq_one (mem_mu.1 hx)
    obtain ⟨j, hj, rfl⟩ := hω.eq_pow_of_pow_eq_one (mem_mu.1 hy)
    by_contra hne
    have h1 := sub_mem (PadicInt.sub_zmodRepr_mem (ω ^ i)) (PadicInt.sub_zmodRepr_mem (ω ^ j))
    rw [e, sub_sub_sub_cancel_right] at h1
    exact h1 (hu i j hi hj fun h => hne (by rw [h]))
  refine ⟨Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_, inj⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
    refine Finset.mem_erase.2 ⟨fun h0 => ?_, Finset.mem_range.2 z.zmodRepr_lt_p⟩
    have h1 := PadicInt.sub_zmodRepr_mem z
    rw [h0, Nat.cast_zero, sub_zero] at h1
    exact h1 (IsUnit.of_pow_eq_one (mem_mu.1 hz) pred_pos.ne')
  · rw [Finset.card_image_of_injOn inj, mu, hω.card_nthRootsFinset,
      Finset.card_erase_of_mem (Finset.mem_range.2 hl.out.pos), Finset.card_range]
end Roots
section Cyc
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
instance charP_powerSeries : CharP k⟦X⟧ l := charP_of_injective_algebraMap (algebraMap k k⟦X⟧).injective l
variable (k l) in

def trace (m : ℤ_[l]) : k⟦X⟧ := 1 + ∑ z ∈ mu l, onePlusPow k l (m * z)
theorem trace_one : ∃ c : k⟦X⟧, trace k l 1 = X ^ (l - 1) * (1 + X * c) := by
  have h1 : ∀ z : ℤ_[l], X ^ l ∣ onePlusPow k l (1 * z) - (1 + X) ^ z.zmodRepr := by
    intro z
    have h := PadicInt.sub_zmodRepr_mem z
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
    obtain ⟨w, hw⟩ := h
    have hz : z = (z.zmodRepr : ℕ) + (l : ℤ_[l]) * w := by linear_combination hw
    conv_rhs => rw [one_mul, hz, opp_add, opp_nat, opp_mul, ← hz, ← mul_sub_one, ← one_pow l, ← sub_pow_char]
    exact (pow_dvd_pow_of_dvd (opp_dvd w) _).mul_left _
  have h2 : 1 + ∑ z ∈ mu l, (1 + X : k⟦X⟧) ^ z.zmodRepr = X ^ (l - 1) := by
    rw [← Finset.sum_image (f := fun a => (1 + X : k⟦X⟧) ^ a) image_mu.2, image_mu.1]
    have h3 := Finset.add_sum_erase (Finset.range l) (fun a => (1 + X : k⟦X⟧) ^ a) (Finset.mem_range.2 hl.out.pos)
    rw [pow_zero] at h3
    rw [h3]
    apply mul_right_cancel₀ (X_ne_zero (R := k))
    have h4 := geom_sum_mul (1 + X : k⟦X⟧) l
    rw [add_sub_cancel_left, frob_eq] at h4
    rw [h4, ← pow_succ, Nat.sub_add_cancel hl.out.pos]
  obtain ⟨c, hc⟩ := Finset.dvd_sum (s := mu l) fun z _ => h1 z
  refine ⟨c, ?_⟩
  have h5 : (X : k⟦X⟧) ^ l = X ^ (l - 1) * X := by rw [← pow_succ, Nat.sub_add_cancel hl.out.pos]
  rw [Finset.sum_sub_distrib, h5] at hc
  rw [trace]
  linear_combination hc + h2
variable (k) in

def act (t : ℤ_[l]) : k⟦X⟧ →ₐ[k] k⟦X⟧ := sb (onePlusPow k l t - 1) (opp_dvd t)
variable (l) in

def Inv (b : k⟦X⟧) : Prop := ∀ z : ℤ_[l], z ^ (l - 1) = 1 → act k z b = b
theorem X_dvd_trace : X ∣ trace k l 1 := by
  obtain ⟨c, hc⟩ := trace_one (k := k) (l := l)
  rw [hc]
  exact (dvd_pow_self _ pred_pos.ne').mul_right _
variable (k l) in

def emb : k⟦X⟧ →ₐ[k] k⟦X⟧ := sb (trace k l 1) X_dvd_trace
variable (k l) in

def fr : k⟦X⟧ →ₐ[k] k⟦X⟧ := sb (X ^ l) (dvd_pow_self _ hl.out.ne_zero)
variable (k l) in

def ga : k⟦X⟧ →ₐ[k] k⟦X⟧ := sb ((1 + X) ^ (1 + l) - 1) (X_dvd_iff.2 gam_const)
end Cyc
end GlobalTheory.CycRing


