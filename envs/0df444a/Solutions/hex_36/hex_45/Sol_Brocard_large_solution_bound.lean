-- Prove2me | solution 1 for Brocard.large_solution_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Tariolle
-- created : 2026-12-17T08:32:31.680353+00:00
-- url     : https://prove2.me/submissions/551e6d08-3448-4906-a6f0-6be191383132
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets
import Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
import Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local
import Definitions.hex_5e.hex_76.Def_OAI_NumberTheory_Beal_PrimitiveSum
import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Definitions.hex_06.hex_a2.Def_OAI_NumberTheory_Beal_Cyclic_Brocard_Defs
import Theorems.hex_19.hex_cd.Thm_OAI_NumberTheory_Beal_Cyclic_Brocard_pair_bound
import Theorems.hex_37.hex_b5.Thm_OAI_NumberTheory_Beal_Cyclic_global_shape_local
import Theorems.hex_73.hex_67.Thm_brocard_endpoint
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
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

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

-- inlined from LargeReduce
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Cyclic.Brocard
open Shape Real
variable {n m : ℕ}

lemma split_factorial (hn : 2 ≤ n) (he : n.factorial + 1 = m^2) :
    ∃ X : ℕ, 0 < X ∧ n.factorial = 4 * (X * (X+1)) ∧ PrimitiveSum X (X+1) 1 := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by decide : 0 < 2) hn
  have hm : m = 2 * (m / 2) + 1 := by
    have t : m ^ 2 % 2 = 1 := by rw [← he,hk]; omega
    rw [sq,Nat.mul_mod] at t
    by_cases h : m % 2 = 0
    · simp [h] at t
    · omega
  let X := m / 2
  have hm' : m = 2 * X + 1 := hm
  have hf : n.factorial = 4 * (X * (X+1)) := by
    rw [hm'] at he
    exact Nat.add_right_cancel (he.trans (by ring))
  have hx : 0 < X := by
    by_contra! hz
    have eq : X = 0 := by omega
    apply n.factorial_ne_zero
    simp [hf,eq]
  exact ⟨X,hx,hf,hx,by omega,by omega,by simp [Nat.coprime_self_add_right],
    by simp, by simp, Or.inr (Or.inl rfl)⟩

theorem obstruction (hg : Global Shape.Local)
    (hn : 15 ≤ n) (he : n.factorial + 1 = m^2) :
    ∃ X : ℕ, 0 < X ∧ n.factorial = 4 * (X * (X+1)) ∧
      0.464 * (log X + log ((X+1:ℕ):ℝ)) ≤
      2 * (max (log ((X+1:ℕ):ℝ) / 3) 10 + 2.333) +
      0.928 * log (primorial n) +
      0.536 * log ((n.choose (n/2) * (n+1) : ℕ) : ℝ) + 1.392 * log 3 := by
  obtain ⟨X,hx,hf,hs⟩ := split_factorial (by omega) he
  refine ⟨X,hx,hf,?_⟩
  have h := pair_bound hg hn hs hf
  rwa [logHt,max_eq_left (show 1 ≤ X+1 by omega),max_eq_right (show X ≤ X+1 by omega)] at h

def Endpoint : Prop :=
  ∀ {n X : ℕ}, 1000000 ≤ n → 0 < X → n.factorial = 4 * (X * (X+1)) →
    2 * (max (log ((X+1:ℕ):ℝ) / 3) 10 + 2.333) +
    0.928 * log (primorial n) +
    0.536 * log ((n.choose (n/2) * (n+1) : ℕ) : ℝ) + 1.392 * log 3 <
    0.464 * (log X + log ((X+1:ℕ):ℝ))

theorem bounded (hg : Global Shape.Local) (hend : Endpoint)
    (he : n.factorial + 1 = m^2) : n < 1000000 := by
  by_contra! hn
  obtain ⟨X,hx,hf,hs⟩ := obstruction hg (by omega) he
  exact not_lt.mpr hs (hend hn hx hf)

end OAI.NumberTheory.Beal.Cyclic.Brocard

section
open OAI OAI.NumberTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.Brocard Real
variable {n A J : ℕ}
set_option maxHeartbeats 800000 in
theorem solution (n m : ℕ) (h : Nat.factorial n + 1 = m ^ 2) :
    n < 10 ^ 6 := by
  have hb := bounded global_shape_local (fun hn hx hf => brocard_endpoint hn hx hf) h
  norm_num
  omega

end
