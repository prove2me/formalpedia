-- Prove2me | Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
-- name    : GroundTheory_FunctionField_DivisorDegree
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T19:05:40.253162+00:00
-- url     : https://prove2.me/theorems/8ec1014f-365e-466f-8ceb-3ff188418e10
-- title:
--   Divisor Degree
-- statement:
--   Definitions and structural lemmas for Divisor Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/DivisorDegree.lean

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Theorems.hex_b9.hex_82.Thm_GroundTheory_FunctionField_Divisor_finrank_L_le_deg_add
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_ac.hex_a7.Thm_GroundTheory_FunctionField_Place_sum_ord_mul_deg_le
import Theorems.hex_ad.hex_39.Thm_GroundTheory_FunctionField_Place_valuation_le_exp_iff
import Theorems.hex_77.hex_9c.Thm_GroundTheory_FunctionField_divisor_eq_zero_of_isAlgebraic
import Theorems.hex_5f.hex_aa.Thm_GroundTheory_FunctionField_mem_principalDivisors
import Theorems.hex_ea.hex_ac.Thm_GroundTheory_FunctionField_poleDivisor_nonneg
import Theorems.hex_04.hex_ec.Thm_GroundTheory_FunctionField_zeroDivisor_sub_poleDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.FunctionField
open Module Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
theorem linearIndependent_pow_of_transcendental {x : K} (hx : Transcendental k x) (N : ℕ) :
    LinearIndependent k fun i : Fin N => x ^ (i : ℕ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set p : k[X] := ∑ j : Fin N, monomial (j : ℕ) (g j) with hp
  have hpx : aeval x p = 0 := by
    rw [hp, map_sum, ← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_monomial, Algebra.smul_def]
  have hp0 : p = 0 := by
    by_contra h
    exact hx ⟨p, h, hpx⟩
  have h := congrArg (fun q : k[X] => q.coeff i) hp0
  simp only [hp, finsetSum_coeff, coeff_monomial, coeff_zero] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hj
    rw [if_neg (fun h' => hj (Fin.ext h'))]
  · intro h'; exact absurd (Finset.mem_univ i) h'
theorem adjoin_inv_eq {x : K} :
    IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)
    rwa [inv_inv] at this
theorem transcendental_inv {x : K} (hx : Transcendental k x) : Transcendental k x⁻¹ :=
  fun h => hx (by simpa using IsAlgebraic.inv_iff.2 h)
variable [IsFunctionField k K]
namespace Divisor
theorem valuation_le_exp_poleDivisor (z : K) (v : Place k K) :
    v.valuation z ≤ WithZero.exp ((poleDivisor z : Divisor k K) v) := by
  by_cases hz : z = 0
  · rw [hz, map_zero]; exact zero_le
  rw [v.valuation_le_exp_iff hz, poleDivisor_apply]
  rcases le_total 0 (-v.ord z) with h | h
  · rw [max_eq_left h]; omega
  · rw [max_eq_right h]; omega
theorem deg_zeroDivisor_le {x : K} (hx : Transcendental k x) :
    deg (zeroDivisor x : Divisor k K) ≤ finrank (IntermediateField.adjoin k {x}) K := by
  classical
  set S := (zeroDivisor x : Divisor k K).support with hS'
  have hS : ∀ v ∈ S, 0 < v.ord x := fun v hv => by
    have h := Finsupp.mem_support_iff.1 hv
    rw [zeroDivisor_apply] at h
    rcases le_or_gt (v.ord x) 0 with h' | h'
    · rw [max_eq_right h'] at h; exact absurd rfl h
    · exact h'
  have h := Place.sum_ord_mul_deg_le hx S hS
  rw [deg_eq_sum]
  calc ∑ v ∈ S, (zeroDivisor x : Divisor k K) v * (v.deg : ℤ)
      = ((∑ v ∈ S, (v.ord x).toNat * v.deg : ℕ) : ℤ) := by
        push_cast
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [zeroDivisor_apply, max_eq_left (hS v hv).le, Int.toNat_of_nonneg (hS v hv).le]
    _ ≤ _ := by exact_mod_cast h
theorem finrank_le_deg_poleDivisor {x : K} (hx : Transcendental k x) :
    (finrank (IntermediateField.adjoin k {x}) K : ℤ) ≤ deg (poleDivisor x : Divisor k K) := by
  classical
  have := finiteDimensional_adjoin hx
  set F := IntermediateField.adjoin k {x} with hF
  set n := finrank F K with hn
  let b := Module.finBasis F K
  set B : Divisor k K := poleDivisor x with hBdef
  set C : Divisor k K := ∑ j, poleDivisor (b j) with hCdef
  set a : ℤ := (finrank k (algebraicClosure k K) : ℤ) with ha
  have hB : 0 ≤ B := poleDivisor_nonneg x
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => poleDivisor_nonneg _
  have hCj : ∀ j, (poleDivisor (b j) : Divisor k K) ≤ C := fun j =>
    Finset.single_le_sum (f := fun j => (poleDivisor (b j) : Divisor k K))
      (fun j _ => poleDivisor_nonneg _) (Finset.mem_univ j)
  have key : ∀ l : ℕ, ((l + 1 : ℤ) * n) ≤ l * deg B + deg C + a := by
    intro l
    set D : Divisor k K := l • B + C with hD'
    have hD : 0 ≤ D := add_nonneg (nsmul_nonneg hB l) hC
    have hmem : ∀ p : Fin (l + 1) × Fin n, x ^ (p.1 : ℕ) * b p.2 ∈ L D := by
      rintro ⟨i, j⟩ v
      rw [map_mul, map_pow]
      have hx' := valuation_le_exp_poleDivisor x v
      have hb' := (valuation_le_exp_poleDivisor (b j) v).trans
        (WithZero.exp_le_exp.2 (Finsupp.le_def.1 (hCj j) v))
      have hBv : 0 ≤ B v := by simpa using Finsupp.le_def.1 hB v
      have hil : ((i : ℕ) : ℤ) ≤ l := by exact_mod_cast Nat.lt_succ_iff.1 i.2
      calc v.valuation x ^ (i : ℕ) * v.valuation (b j)
          ≤ WithZero.exp (B v) ^ (i : ℕ) * WithZero.exp (C v) :=
            mul_le_mul' (pow_le_pow_left' hx' _) hb'
        _ ≤ WithZero.exp (D v) := by
            rw [← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_le_exp]
            simp only [hD', Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
            have := mul_le_mul_of_nonneg_right hil hBv
            linarith
    let G : Fin (l + 1) × Fin n → L D := fun p => ⟨x ^ (p.1 : ℕ) * b p.2, hmem p⟩
    have hli : LinearIndependent k G := by
      apply LinearIndependent.of_comp (L D).subtype
      have hb' : LinearIndependent k fun i : Fin (l + 1) =>
          (IntermediateField.AdjoinSimple.gen k x) ^ (i : ℕ) := by
        apply LinearIndependent.of_comp F.val.toLinearMap
        have h := linearIndependent_pow_of_transcendental hx (l + 1)
        have heq : (F.val.toLinearMap ∘ fun i : Fin (l + 1) =>
            (IntermediateField.AdjoinSimple.gen k x) ^ (i : ℕ)) =
            fun i : Fin (l + 1) => x ^ (i : ℕ) := by
          funext i
          simp
        rw [heq]
        exact h
      convert linearIndependent_smul hb' b.linearIndependent using 1
      funext p
      simp [G, Algebra.smul_def]
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    have hLD := finrank_L_le_deg_add hD
    have hdeg : deg D = l * deg B + deg C := by
      rw [hD', map_add, map_nsmul, nsmul_eq_mul]
    have : ((l + 1 : ℕ) * n : ℕ) ≤ (finrank k (L D) : ℤ) := by exact_mod_cast hcard
    push_cast at this
    linarith
  by_contra hlt
  push Not at hlt
  have hC0 := deg_nonneg hC
  have hB0 := deg_nonneg hB
  have ha0 : 0 ≤ a := Int.natCast_nonneg _
  have h := key (deg C + a).toNat
  rw [Int.toNat_of_nonneg (by omega)] at h
  nlinarith
theorem deg_poleDivisor {x : K} (hx : Transcendental k x) :
    deg (poleDivisor x : Divisor k K) = finrank (IntermediateField.adjoin k {x}) K := by
  refine le_antisymm ?_ (finrank_le_deg_poleDivisor hx)
  have h := deg_zeroDivisor_le (transcendental_inv hx)
  rw [zeroDivisor_inv, adjoin_inv_eq] at h
  exact h
theorem deg_zeroDivisor {x : K} (hx : Transcendental k x) :
    deg (zeroDivisor x : Divisor k K) = finrank (IntermediateField.adjoin k {x}) K := by
  have h := deg_poleDivisor (transcendental_inv hx)
  rw [poleDivisor_inv, adjoin_inv_eq] at h
  exact h
theorem deg_divisor (x : K) : deg (divisor x : Divisor k K) = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases halg : IsAlgebraic k x
  · rw [divisor_eq_zero_of_isAlgebraic halg hx0, map_zero]
  rw [← zeroDivisor_sub_poleDivisor, map_sub, deg_zeroDivisor halg, deg_poleDivisor halg,
    sub_self]
end Divisor
variable (k K) in

noncomputable abbrev Pic := Divisor k K ⧸ principalDivisors k K
namespace Pic
noncomputable def deg : Pic k K →+ ℤ :=
  QuotientAddGroup.lift (principalDivisors k K) Divisor.deg (by
    intro D hD
    obtain ⟨x, -, rfl⟩ := mem_principalDivisors.1 hD
    simpa [AddMonoidHom.mem_ker] using Divisor.deg_divisor x)
end Pic
variable (k K) in

noncomputable abbrev Pic0 : AddSubgroup (Pic k K) := (Pic.deg (k := k) (K := K)).ker
end GroundTheory.FunctionField


