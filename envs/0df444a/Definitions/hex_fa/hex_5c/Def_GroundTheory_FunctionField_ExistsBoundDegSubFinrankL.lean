-- Prove2me | Definitions.hex_fa.hex_5c.Def_GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
-- name    : GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:13:34.458997+00:00
-- url     : https://prove2.me/theorems/fa5cd651-303d-5dac-9f7a-179ed901842f
-- title:
--   Exists Bound Deg Sub Finrank L
-- statement:
--   Definitions and structural lemmas for Exists Bound Deg Sub Finrank L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ExistsBoundDegSubFinrankL.lean

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
import Theorems.hex_c4.hex_77.Thm_GroundTheory_FunctionField_Divisor_finiteDimensional_relSpace_of_le
import Theorems.hex_c3.hex_ea.Thm_GroundTheory_FunctionField_Divisor_finrank_L_add_divisor
import Theorems.hex_77.hex_8d.Thm_GroundTheory_FunctionField_Divisor_finrank_L_le_of_le
import Theorems.hex_10.hex_4c.Thm_GroundTheory_FunctionField_Divisor_finrank_relSpace
import Theorems.hex_86.hex_73.Thm_GroundTheory_FunctionField_Divisor_mem_L_iff_le
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_a4.hex_db.Thm_GroundTheory_FunctionField_Place_ord_nonneg_iff
import Theorems.hex_25.hex_91.Thm_GroundTheory_FunctionField_Place_valuation_eq_exp_neg_ord
import Theorems.hex_ea.hex_ac.Thm_GroundTheory_FunctionField_poleDivisor_nonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.FunctionField
open Module Repartition
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
namespace Divisor
theorem deg_sub_finrank_L_mono {D E : Divisor k K} (h : D ≤ E) :
    deg D - (finrank k (L D) : ℤ) ≤ deg E - finrank k (L E) := by
  have := finrank_L_le_of_le h
  linarith
theorem exists_bound_deg_sub_finrank_L :
    ∃ γ : ℤ, ∀ D : Divisor k K, deg D - (finrank k (L D) : ℤ) ≤ γ := by
  classical
  obtain ⟨x, hx, hfin⟩ := IsFunctionField.exists_transcendental_finiteDimensional (k := k) (K := K)
  set F := IntermediateField.adjoin k {x} with hF
  set n := finrank F K with hn
  let b := Module.finBasis F K
  set B : Divisor k K := poleDivisor x with hBdef
  set C : Divisor k K := ∑ j, poleDivisor (b j) with hCdef
  have hB : 0 ≤ B := poleDivisor_nonneg x
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => poleDivisor_nonneg _
  have hCj : ∀ j, (poleDivisor (b j) : Divisor k K) ≤ C := fun j =>
    Finset.single_le_sum (f := fun j => (poleDivisor (b j) : Divisor k K))
      (fun j _ => poleDivisor_nonneg _) (Finset.mem_univ j)
  have key : ∀ l : ℕ, ((l + 1 : ℤ) * n) ≤ finrank k (L (l • B + C)) := by
    intro l
    set D : Divisor k K := l • B + C with hD'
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
    have : ((l + 1 : ℕ) * n : ℕ) ≤ (finrank k (L D) : ℤ) := by exact_mod_cast hcard
    push_cast at this
    linarith
  have hdegB : deg B = n := deg_poleDivisor hx
  have hn1 : 0 < n := Module.finrank_pos
  refine ⟨deg C - n, fun D => ?_⟩
  set A₁ : Divisor k K := D ⊔ 0 with hA₁def
  have hA₁ : 0 ≤ A₁ := le_sup_right
  have h1 := deg_sub_finrank_L_mono (le_sup_left : D ≤ A₁)
  set l := (deg A₁).toNat with hldef
  have hl : (l : ℤ) = deg A₁ := Int.toNat_of_nonneg (deg_nonneg hA₁)
  set El : Divisor k K := l • B + C with hEl
  have hdegEl : deg El = l * n + deg C := by
    rw [hEl, map_add, map_nsmul, hdegB, nsmul_eq_mul]
  have hkey := key l
  have hle : El - A₁ ≤ El := sub_le_self _ hA₁
  have h2 := finrank_L_le_of_le hle
  rw [map_sub] at h2
  have hpos : 0 < finrank k (L (El - A₁)) := by
    have hn1' : (1 : ℤ) ≤ n := by exact_mod_cast hn1
    have : ((l : ℤ) + 1) * 1 ≤ ((l : ℤ) + 1) * n := mul_le_mul_of_nonneg_left hn1' (by positivity)
    have : (0 : ℤ) < finrank k (L (El - A₁)) := by linarith
    exact_mod_cast this
  obtain ⟨z, hz⟩ := finrank_pos_iff_exists_ne_zero.1 hpos
  have hz0 : (z : K) ≠ 0 := fun h => hz (Subtype.ext h)
  have hzL := (mem_L_iff_le hz0).1 z.2
  set D₁ : Divisor k K := A₁ + divisor (z : K)⁻¹ with hD₁
  have hD₁El : D₁ ≤ El := by
    rw [hD₁, divisor_inv, ← sub_eq_add_neg, ← sub_nonneg]
    have : El - (A₁ - divisor (z : K)) = divisor (z : K) + (El - A₁) := by abel
    rw [this]
    exact hzL
  have hlD₁ : finrank k (L D₁) = finrank k (L A₁) := finrank_L_add_divisor A₁ (inv_ne_zero hz0)
  have hdegD₁ : deg D₁ = deg A₁ := by rw [hD₁, map_add, deg_divisor, add_zero]
  have h3 := deg_sub_finrank_L_mono hD₁El
  rw [hlD₁, hdegD₁] at h3
  linarith
end Divisor
open Divisor
theorem bddAbove_range_deg_add_one_sub :
    BddAbove (Set.range fun D : Divisor k K => deg D + 1 - (finrank k (L D) : ℤ)) := by
  obtain ⟨γ, hγ⟩ := exists_bound_deg_sub_finrank_L (k := k) (K := K)
  refine ⟨γ + 1, ?_⟩
  rintro _ ⟨D, rfl⟩
  have := hγ D
  simp only
  linarith
variable (k K) in

noncomputable def genusInt : ℤ :=
  sSup (Set.range fun D : Divisor k K => deg D + 1 - (finrank k (L D) : ℤ))
theorem le_genusInt (D : Divisor k K) : deg D + 1 - (finrank k (L D) : ℤ) ≤ genusInt k K :=
  le_csSup bddAbove_range_deg_add_one_sub ⟨D, rfl⟩
theorem exists_eq_genusInt : ∃ D : Divisor k K, deg D + 1 - (finrank k (L D) : ℤ) = genusInt k K := by
  obtain ⟨D, hD⟩ := Int.csSup_mem (Set.range_nonempty _) (bddAbove_range_deg_add_one_sub (k := k) (K := K))
  exact ⟨D, hD⟩
theorem eq_genusInt_of_le {D E : Divisor k K}
    (hD : deg D + 1 - (finrank k (L D) : ℤ) = genusInt k K) (h : D ≤ E) :
    deg E + 1 - (finrank k (L E) : ℤ) = genusInt k K :=
  le_antisymm (le_genusInt E) (by have := deg_sub_finrank_L_mono h; linarith)
variable (k K) in

noncomputable def genus : ℕ := (genusInt k K).toNat
namespace Divisor
theorem exists_mem_A (a : Repartition k K) : ∃ D : Divisor k K, a ∈ A D := by
  classical
  have hsupp : (Function.support fun v : Place k K => max (-v.ord (a v)) 0) ⊆
      {v | a v ∉ v.ring} := by
    intro v hv
    rw [Function.mem_support] at hv
    show a v ∉ v.ring
    intro hmem
    apply hv
    by_cases h0 : a v = 0
    · simp [h0]
    · have := (v.ord_nonneg_iff h0).2 hmem
      exact max_eq_right (by omega)
  refine ⟨Finsupp.ofSupportFinite _ (a.finite_not_mem.subset hsupp), fun v => ?_⟩
  rw [Finsupp.ofSupportFinite_coe]
  by_cases h0 : a v = 0
  · rw [h0, map_zero]; exact zero_le
  · rw [v.valuation_eq_exp_neg_ord h0, WithZero.exp_le_exp]
    exact le_max_left _ _
theorem sup_principal_eq_top {E : Divisor k K}
    (hE : deg E + 1 - (finrank k (L E) : ℤ) = genusInt k K) : A E ⊔ principal k K = ⊤ := by
  rw [eq_top_iff]
  intro a _
  obtain ⟨Da, ha⟩ := exists_mem_A a
  have hEE₁ : E ≤ E ⊔ Da := le_sup_left
  have hE₁ := eq_genusInt_of_le hE hEE₁
  have hrank := finrank_relSpace hEE₁
  have := finiteDimensional_relSpace_of_le hEE₁
  have h0 : finrank k (relSpace E (E ⊔ Da)) = 0 := by
    have : (finrank k (relSpace E (E ⊔ Da)) : ℤ) = 0 := by rw [hrank]; linarith
    exact_mod_cast this
  have hbot : relSpace E (E ⊔ Da) = ⊥ := Submodule.finrank_eq_zero.1 h0
  have haE₁ : a ∈ A (E ⊔ Da) := A_mono le_sup_right ha
  have hmem : (A E ⊔ principal k K).mkQ a ∈ relSpace E (E ⊔ Da) :=
    Submodule.mem_map_of_mem (Submodule.mem_sup_left haE₁)
  rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
  exact hmem
theorem relSpace_sup_eq_top (D : Divisor k K) {E : Divisor k K}
    (hE : deg E + 1 - (finrank k (L E) : ℤ) = genusInt k K) : relSpace D (D ⊔ E) = ⊤ := by
  rw [relSpace, sup_principal_eq_top (eq_genusInt_of_le hE le_sup_right), Submodule.map_top,
    Submodule.range_mkQ]
instance finiteDimensional_quotient (D : Divisor k K) :
    FiniteDimensional k (Repartition k K ⧸ (A D ⊔ principal k K)) := by
  obtain ⟨E, hE⟩ := exists_eq_genusInt (k := k) (K := K)
  have h := relSpace_sup_eq_top D hE
  have := finiteDimensional_relSpace_of_le (le_sup_left : D ≤ D ⊔ E)
  rw [h] at this
  exact Module.Finite.equiv Submodule.topEquiv
noncomputable def indexOfSpeciality (D : Divisor k K) : ℕ :=
  finrank k (Repartition k K ⧸ (A D ⊔ principal k K))
end Divisor
end GroundTheory.FunctionField


