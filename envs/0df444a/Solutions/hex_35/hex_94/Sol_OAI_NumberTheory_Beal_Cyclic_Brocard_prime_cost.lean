-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Cyclic.Brocard.prime_cost
-- status  : ACCEPTED   (prove)
-- author  : @Tariolle
-- created : 2026-12-17T08:32:22.246901+00:00
-- url     : https://prove2.me/submissions/b3ab55e4-0437-4fef-a383-79854aa6d3ad

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets
import Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
import Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local
import Definitions.hex_5e.hex_76.Def_OAI_NumberTheory_Beal_PrimitiveSum
import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Definitions.hex_06.hex_a2.Def_OAI_NumberTheory_Beal_Cyclic_Brocard_Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- inlined from PrimeBook
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace OAI.NumberTheory.Beal.Cyclic.Brocard
open Shape Real
variable {n A J : ℕ}

lemma val_mul (h : PrimitiveSum A J 1) (hf : n.factorial = 4 * (A * J)) (p : ℕ) :
    n.factorial.factorization p =
    (if p = 2 then 2 else 0) + (A.factorization p + J.factorization p) := by
  have ha := h.a_pos.ne'
  have hj := h.b_pos.ne'
  rw [hf, Nat.factorization_mul (by decide) (mul_ne_zero ha hj),
      Nat.factorization_mul ha hj, show 4 = 2^2 from rfl, Nat.prime_two.factorization_pow]
  simp [Finsupp.single_apply, eq_comm]

lemma fac_ge {p k : ℕ} (hp : p.Prime) (hk : p*k ≤ n) :
    k ≤ n.factorial.factorization p := by
  have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero (p*k))
    (Nat.factorial_ne_zero n)).mpr (Nat.factorial_dvd_factorial hk) p
  rw [Nat.factorization_factorial_mul hp] at h
  omega

lemma small_vals (hn : 15 ≤ n) (h : PrimitiveSum A J 1)
    (hf : n.factorial = 4 * (A * J)) :
    2 ≤ A.factorization 2 + J.factorization 2 ∧
    5 ≤ A.factorization 3 + J.factorization 3 := by
  have h2 := fac_ge (n:=n) (k:=4) Nat.prime_two (by omega)
  have h3 := fac_ge (n:=n) (k:=5) Nat.prime_three (by omega)
  rw [val_mul h hf] at h2 h3
  norm_num at h2 h3
  omega

end OAI.NumberTheory.Beal.Cyclic.Brocard

section
open OAI OAI.NumberTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.Brocard Real
variable {n A J : ℕ}
set_option maxHeartbeats 800000 in
theorem solution (hn : 15 ≤ n) (h : PrimitiveSum A J 1)
    (hf : n.factorial = 4 * (A * J)) (p : Nat.Primes) :
    let k := A.factorization p.val + J.factorization p.val
    (0 < k → 1 ≤ (primorial n).factorization p.val) ∧
    (k = 1 → 1 ≤ (n.choose (n/2) * (n+1)).factorization p.val) := by
  have hp := p.property
  have aux := val_mul h hf p.val
  have small : 0 < A.factorization p.val + J.factorization p.val → p.val ≤ n := by
    intro hk
    by_contra! hnp
    rw [Nat.factorization_factorial_eq_zero_of_lt hnp] at aux
    omega
  constructor
  · intro hk
    exact hp.factorization_pos_of_dvd (primorial_ne_zero _) (hp.dvd_primorial_iff.mpr (small hk))
  · intro h1
    have pne : p.val ≠ 2 := by
      intro pe
      have hh := (small_vals hn h hf).1
      rw [pe] at h1
      omega
    rw [if_neg pne, zero_add, h1] at aux
    have low : n/2 < p.val := by
      by_contra! hp'
      have := fac_ge (n:=n) (k:=2) hp (by omega)
      omega
    have lim := small (by omega)
    have hpos := Nat.choose_pos (show n/2 ≤ n by omega)
    apply hp.factorization_pos_of_dvd (by positivity)
    by_cases hc : n - n/2 < p.val
    · exact dvd_mul_of_dvd_left (hp.dvd_choose low hc lim) _
    · apply dvd_mul_of_dvd_right
      exact ⟨2, by omega⟩

end
