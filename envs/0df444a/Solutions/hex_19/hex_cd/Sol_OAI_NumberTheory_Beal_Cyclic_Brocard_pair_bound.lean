-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Cyclic.Brocard.pair_bound
-- status  : ACCEPTED   (prove)
-- author  : @Tariolle
-- created : 2026-12-17T08:32:28.977358+00:00
-- url     : https://prove2.me/submissions/8a5e4c07-e526-4191-b7a4-870e13a4133f

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets
import Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
import Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local
import Definitions.hex_5e.hex_76.Def_OAI_NumberTheory_Beal_PrimitiveSum
import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Definitions.hex_06.hex_a2.Def_OAI_NumberTheory_Beal_Cyclic_Brocard_Defs
import Theorems.hex_ad.hex_95.Thm_OAI_NumberTheory_Beal_Cyclic_Brocard_height_of_global
import Theorems.hex_35.hex_94.Thm_OAI_NumberTheory_Beal_Cyclic_Brocard_prime_cost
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

-- inlined from OAI.NumberTheory.Beal.Cyclic.PrimeSum
/-! Convenience lemmas for prime sums and valuations. -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Function

structure HasPrimeSum (f : Nat.Primes → ℝ) (x : ℝ) : Prop where
  fin : f.HasFiniteSupport
  eq : primeSum f = x

namespace HasPrimeSum

variable {f g : Nat.Primes → ℝ} {x y : ℝ}

lemma add (h : HasPrimeSum f x) (k : HasPrimeSum g y) :
    HasPrimeSum (fun p => f p + g p) (x + y) := by
  refine ⟨h.fin.add k.fin, ?_⟩
  rw [← h.eq, ← k.eq]
  simp only [primeSum, add_mul]
  exact finsum_add_distrib (h.fin.mul_left _) (k.fin.mul_left _)

lemma neg (h : HasPrimeSum f x) : HasPrimeSum (fun p => -f p) (-x) := by
  refine ⟨h.fin.neg, ?_⟩
  rw [← h.eq]
  simp only [primeSum, neg_mul, finsum_neg_distrib]

lemma sub (h : HasPrimeSum f x) (k : HasPrimeSum g y) :
    HasPrimeSum (fun p => f p - g p) (x - y) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma const_mul (r : ℝ) (h : HasPrimeSum f x) :
    HasPrimeSum (fun p => r * f p) (r * x) := by
  refine ⟨h.fin.mul_right (fun _ => r), ?_⟩
  rw [← h.eq]
  simp only [primeSum, mul_assoc, ← mul_finsum]

lemma factorization (n : ℕ) :
    HasPrimeSum (fun p => (n.factorization p.val : ℝ)) (log n) := by
  constructor
  · exact (n.factorization.hasFiniteSupport.comp (g := fun a : ℕ => (a : ℝ)) (by simp))
      |>.comp_of_injective (g := fun p : Nat.Primes => p.val) Subtype.val_injective
  · rw [log_nat_eq_sum_factorization]
    refine (finsum_subtype_eq_finsum_cond (f := fun p => (n.factorization p : ℝ) * log p)
      Nat.Prime).trans (finsum_cond_eq_sum_of_cond_iff _ ?_)
    intro p hp
    have ne : n.factorization p ≠ 0 := by intro h; simp [h] at hp
    exact iff_of_true (by by_contra h; exact ne (Nat.factorization_eq_zero_of_not_prime n h))
      (Finsupp.mem_support_iff.mpr ne)

lemma single {p : ℕ} (hp : p.Prime) (x : ℝ) :
    HasPrimeSum (fun q => if q.val = p then x else 0) (x * log p) := by
  let r : Nat.Primes := ⟨p, hp⟩
  have ne (q : Nat.Primes) (h : q ≠ r) : q.val ≠ p := fun e => h (Subtype.ext e)
  constructor
  · refine (Set.finite_singleton r).subset ?_
    intro q h
    by_contra e
    exact h (if_neg (ne q (by simpa using e)))
  · rw [primeSum, finsum_eq_single _ r]
    · simp [r]
    · exact fun q h => by simp [ne q h]

lemma one {p : ℕ} (hp : p.Prime) :
    HasPrimeSum (fun q => if q.val = p then 1 else 0) (log p) := by
  simpa only [one_mul] using single hp 1

lemma three : HasPrimeSum (fun q => if q.val = 3 then 1 else 0) (log 3) := by
  simpa only [Nat.cast_ofNat] using one Nat.prime_three

end HasPrimeSum

variable {p : ℕ} [hp : Fact p.Prime] {x : PadicAlgCl p} {c d : ℝ}

end OAI.NumberTheory.Beal.Cyclic

-- inlined from OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Shape Real

namespace DegreeSix

variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}

/-! ## Constants -/

/-! ## Active primes -/

variable {s : Bool} {m M : ℝ}

/-! ## Inactive primes -/

/-! ## Local calculations -/

variable {x y : PadicAlgCl p.val} {X Y : ℤ}

/-! ## Archimedean estimate -/

/-! ## Envelope -/

end DegreeSix

open DegreeSix

end OAI.NumberTheory.Beal.Cyclic

-- inlined from HeightBridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace OAI.NumberTheory.Beal.Cyclic.Brocard
open Shape DegreeSix Real

variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J : ℕ}

lemma finite_contribution (A J : ℕ) : (contribution A J).HasFiniteSupport := by
  refine ((HasPrimeSum.factorization A).fin.union (HasPrimeSum.factorization J).fin).subset ?_
  intro p h
  by_contra he
  simp [Function.mem_support] at he
  exact h (by simp [contribution, gain, he.1, he.2])

end OAI.NumberTheory.Beal.Cyclic.Brocard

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

lemma numerical_cost (p : Nat.Primes) (k a b : ℕ)
    (ha : 0 < k → 1 ≤ a) (hb : k = 1 → 1 ≤ b) :
    0.464 * (k:ℝ) - 0.928 * a - 0.536 * b - 1.392 * (if p.val = 3 then 1 else 0) ≤
      gain p true k + gain p false k := by
  have ha0 : (0:ℝ) ≤ a := by positivity
  have hb0 : (0:ℝ) ≤ b := by positivity
  by_cases hk0 : k = 0
  · subst k
    by_cases hp : p.val = 3 <;> norm_num [gain,hp] <;> linarith
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha (by omega)
  by_cases hk1 : k = 1
  · have h2 : (1:ℝ) ≤ b := by exact_mod_cast hb hk1
    subst k
    by_cases hp : p.val = 3 <;> norm_num [gain,hp] <;> linarith
  by_cases hp : p.val = 3 <;> norm_num [gain, rate, hp, hk0, hk1] <;> linarith

lemma pair_cost (hn : 15 ≤ n) (h : PrimitiveSum A J 1)
    (hf : n.factorial = 4 * (A * J)) (p : Nat.Primes) :
    0.464 * ((A.factorization p.val : ℝ) + J.factorization p.val) -
      0.928 * (primorial n).factorization p.val -
      0.536 * (n.choose (n/2) * (n+1)).factorization p.val -
      1.392 * (if p.val = 3 then 1 else 0) ≤
      contribution A J p + contribution J A p := by
  have ⟨ha,hb⟩ := prime_cost hn h hf p
  have cost := numerical_cost p _ _ _ ha hb
  push_cast at cost
  by_cases pa : p.val ∣ A
  · have pj : ¬p.val ∣ J := fun hj =>
      p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa hj)
    simpa [contribution, Nat.factorization_eq_zero_of_not_dvd pj,
      show gain p false 0 = 0 from rfl, show gain p true 0 = 0 from rfl] using cost
  · simpa [contribution, Nat.factorization_eq_zero_of_not_dvd pa,
      show gain p false 0 = 0 from rfl, show gain p true 0 = 0 from rfl,
      add_comm] using cost

lemma compare {f g : Nat.Primes → ℝ} {a b : ℝ}
    (hf : HasPrimeSum f a) (hg : HasPrimeSum g b) (h : ∀ p, f p ≤ g p) : a ≤ b := by
  rw [← hf.eq, ← hg.eq, primeSum, primeSum]
  refine finsum_le_finsum' (hf.fin.mul_left _) (hg.fin.mul_left _) ?_
  intro p
  exact mul_le_mul_of_nonneg_right (h p) (log_nonneg (by exact_mod_cast p.property.one_le))

end OAI.NumberTheory.Beal.Cyclic.Brocard

section
open OAI OAI.NumberTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.Brocard Real
variable {n A J : ℕ}
set_option maxHeartbeats 800000 in
theorem solution (hg : Global Shape.Local)
    (hn : 15 ≤ n) (h : PrimitiveSum A J 1)
    (hf : n.factorial = 4 * (A * J)) :
    0.464 * (log A + log J) ≤
      2 * (max (logHt A J 1 / 3) 10 + 2.333) +
      0.928 * log (primorial n) +
      0.536 * log ((n.choose (n/2) * (n+1) : ℕ) : ℝ) + 1.392 * log 3 := by
  have hp := ((((HasPrimeSum.factorization A).add (HasPrimeSum.factorization J)).const_mul 0.464).sub
    ((HasPrimeSum.factorization (primorial n)).const_mul 0.928))
  have hs := (hp.sub ((HasPrimeSum.factorization (n.choose (n/2) * (n+1))).const_mul 0.536)).sub
    (HasPrimeSum.three.const_mul 1.392)
  have hf1 : HasPrimeSum (contribution A J) (primeSum (contribution A J)) :=
    ⟨finite_contribution A J, rfl⟩
  have hf2 : HasPrimeSum (contribution J A) (primeSum (contribution J A)) :=
    ⟨finite_contribution J A, rfl⟩
  have hsum := compare hs (hf1.add hf2) (pair_cost hn h hf)
  obtain ⟨h2,h3⟩ := small_vals hn h hf
  have hleft := height_of_global hg h (by omega) h3
  have hright := height_of_global hg h.bac (by omega) (by omega)
  have eq : logHt J A 1 = logHt A J 1 := by rw [logHt,logHt,max_left_comm]
  rw [eq] at hright
  linarith

end
