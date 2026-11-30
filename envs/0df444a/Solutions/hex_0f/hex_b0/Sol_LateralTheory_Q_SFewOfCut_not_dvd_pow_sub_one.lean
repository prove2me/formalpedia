-- Prove2me | solution 1 for LateralTheory.Q.SFewOfCut.not_dvd_pow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:03:25.80553+00:00
-- url     : https://prove2.me/submissions/04676059-dbe8-44cb-915f-25e8a396d4c9

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut
import Theorems.hex_9e.hex_9a.Thm_LateralTheory_Q_SFewOfCut_one_add_pow_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace IsDedekindDomain UpperTheory.V.KL UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SFewOfCut
namespace LateralTheory.Q.SFewOfCut
theorem _root_.solution (l c M d : ℕ) (hl : l.Prime) (hM : M < l ^ c) (hd0 : 0 < d) (hd : d < M) :
    ¬ (l : ℤ) ^ (c + M) ∣ (1 + (l : ℤ) ^ c) ^ d - 1 := by
  obtain ⟨t, ht⟩ := one_add_pow_eq ((l : ℤ) ^ c) d
  have hl0 : (l : ℤ) ^ c ≠ 0 := pow_ne_zero _ (by exact_mod_cast hl.ne_zero)
  rw [ht, add_sub_cancel_left, pow_add, mul_dvd_mul_iff_left hl0]
  intro h
  have key : ∀ j, j ≤ c → j ≤ M → l ^ j ≤ d := by
    intro j hjc hjM
    have h1 : (l : ℤ) ^ j ∣ (d : ℤ) + (l : ℤ) ^ c * t := (pow_dvd_pow _ hjM).trans h
    have h2 : (l : ℤ) ^ j ∣ (d : ℤ) := (dvd_add_left ((pow_dvd_pow _ hjc).mul_right t)).1 h1
    exact Nat.le_of_dvd hd0 (by exact_mod_cast h2)
  rcases le_total c M with h1 | h1
  · have := key c le_rfl h1; omega
  · have := key M h1 le_rfl
    have := Nat.lt_pow_self (n := M) hl.one_lt
    omega
end LateralTheory.Q.SFewOfCut
