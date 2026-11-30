-- Prove2me | solution 1 for UpperTheory.KStar.Cyc.root_eq_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:33:58.816393+00:00
-- url     : https://prove2.me/submissions/6ee0d292-6de8-42f8-8d21-aba043cf4739

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_ec.hex_f4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FiniteDimensionalRoots
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open UpperTheory UpperTheory.KStar UpperTheory.KStar.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.KStar.Cyc
theorem _root_.solution {Ω : Type} [Field Ω] (A : ValuationSubring Ω) (hA : A.valuation (l : Ω) < 1) {m : ℕ}
    (hm : ¬ l ∣ m) {u : Ω} (hu : u ^ m = 1) (h : A.valuation (u - 1) < 1) : u = 1 := by
  by_contra hne
  have hm0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero l)
  have hsum : ∑ i ∈ Finset.range m, u ^ i = 0 := by
    have := mul_geom_sum u m
    rw [hu, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have hvu : A.valuation u = 1 := by
    have : A.valuation u ^ m = 1 := by rw [← map_pow, hu, map_one]
    rcases lt_trichotomy (A.valuation u) 1 with h' | h' | h'
    · exact absurd this (pow_lt_one₀ zero_le h' hm0).ne
    · exact h'
    · exact absurd this (one_lt_pow₀ h' hm0).ne'
  have hpow : ∀ i : ℕ, A.valuation (u ^ i - 1) < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have e : u ^ (i + 1) - 1 = u ^ i * (u - 1) + (u ^ i - 1) := by ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ ih
      rw [map_mul, map_pow, hvu, one_pow, one_mul]; exact h
  have hmv : A.valuation (m : Ω) < 1 := by
    have e : (m : Ω) = -∑ i ∈ Finset.range m, (u ^ i - 1) := by
      rw [Finset.sum_sub_distrib, hsum]; simp
    rw [e, Valuation.map_neg]
    exact Valuation.map_sum_lt _ one_ne_zero fun i _ => hpow i
  have hcop : Nat.Coprime l m := ((Fact.out : l.Prime).coprime_iff_not_dvd).2 hm
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hint : ∀ z : ℤ, A.valuation (z : Ω) ≤ 1 := fun z => (A.valuation_le_one_iff _).2 (intCast_mem A z)
  have e : (a : Ω) * l + b * m = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Ω) hab
  have : A.valuation ((a : Ω) * l + b * m) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    · exact mul_lt_one_of_nonneg_of_lt_one_right (hint a) zero_le hA
    · exact mul_lt_one_of_nonneg_of_lt_one_right (hint b) zero_le hmv
  rw [e, map_one] at this
  exact lt_irrefl _ this
end UpperTheory.KStar.Cyc
