-- Prove2me | Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
-- name    : Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:04:24.365056+00:00
-- url     : https://prove2.me/theorems/f0bce7ba-7dc2-465c-b40b-60cf254215e7
-- title:
--   Binary Forms Example
-- statement:
--   Definitions and structural lemmas for Binary Forms Example, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply


set_option autoImplicit false
open Polynomial
namespace Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
section Form
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
end Form
def glOperatorOnSequences (K : Type) [Field K] (y d : ℕ) : Unit ⊕ Fin 1 → Unit ⊕ Fin 1 → Module.End K (ℕ → K)
  | Sum.inl _, Sum.inl _ => LinearMap.pi fun j => (((y + d : ℕ) : K) - j) • LinearMap.proj j
  | Sum.inl _, Sum.inr _ => LinearMap.pi fun j => ((j : K) + 1) • LinearMap.proj (j + 1)
  | Sum.inr _, Sum.inl _ => LinearMap.pi fun j =>
      match j with
      | 0 => 0
      | i + 1 => ((d : K) - i) • LinearMap.proj i
  | Sum.inr _, Sum.inr _ => LinearMap.pi fun j => ((y : K) + j) • LinearMap.proj j
section Inst
variable (K : Type) [Field K] (y d : ℕ)
theorem glOperator_diag_first_apply (a b : Unit) (x : ℕ → K) (j : ℕ) :
    glOperatorOnSequences K y d (Sum.inl a) (Sum.inl b) x j = (((y + d : ℕ) : K) - j) * x j := rfl
theorem glOperator_raising_apply (a : Unit) (b : Fin 1) (x : ℕ → K) (j : ℕ) :
    glOperatorOnSequences K y d (Sum.inl a) (Sum.inr b) x j = ((j : K) + 1) * x (j + 1) := rfl
theorem glOperator_lowering_zero (a : Fin 1) (b : Unit) (x : ℕ → K) : glOperatorOnSequences K y d (Sum.inr a) (Sum.inl b) x 0 = 0 := rfl
theorem glOperator_lowering_apply (a : Fin 1) (b : Unit) (x : ℕ → K) (j : ℕ) :
    glOperatorOnSequences K y d (Sum.inr a) (Sum.inl b) x (j + 1) = ((d : K) - j) * x j := rfl
theorem glOperator_diag_second_apply (a b : Fin 1) (x : ℕ → K) (j : ℕ) :
    glOperatorOnSequences K y d (Sum.inr a) (Sum.inr b) x j = ((y : K) + j) * x j := rfl
theorem glOperator_commutator (a b c e : Unit ⊕ Fin 1) :
    glOperatorOnSequences K y d a b * glOperatorOnSequences K y d c e - glOperatorOnSequences K y d c e * glOperatorOnSequences K y d a b =
      (if b = c then glOperatorOnSequences K y d a e else 0) - (if e = a then glOperatorOnSequences K y d c b else 0) := by
  refine LinearMap.ext fun x => funext fun j => ?_
  have key : ∀ a : Unit ⊕ Fin 1, a = Sum.inl () ∨ a = Sum.inr 0 := by
    rintro (a | a)
    · exact Or.inl rfl
    · exact Or.inr (congrArg Sum.inr (Subsingleton.elim _ _))
  rcases key a with rfl | rfl <;> rcases key b with rfl | rfl <;> rcases key c with rfl | rfl <;>
    rcases key e with rfl | rfl <;> rcases j with _ | j <;>
    simp [glOperator_diag_first_apply, glOperator_raising_apply, glOperator_lowering_zero, glOperator_lowering_apply, glOperator_diag_second_apply] <;> ring
def binaryFormCoords : Submodule K (ℕ → K) where
  carrier := {x | ∀ j, d < j → x j = 0}
  add_mem' := by
    intro a b ha hb j hj
    rw [Pi.add_apply, ha j hj, hb j hj, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c a ha j hj
    rw [Pi.smul_apply, ha j hj, smul_zero]
theorem glOperator_preserves_binaryFormCoords (a b : Unit ⊕ Fin 1) : ∀ x ∈ binaryFormCoords K d, glOperatorOnSequences K y d a b x ∈ binaryFormCoords K d := by
  intro x hx j hj
  rcases a with a | a <;> rcases b with b | b
  · rw [glOperator_diag_first_apply, hx j hj, mul_zero]
  · rw [glOperator_raising_apply, hx (j + 1) (by omega), mul_zero]
  · rcases j with _ | j
    · rfl
    · rw [glOperator_lowering_apply]
      rcases Nat.lt_or_ge d j with h | h
      · rw [hx j h, mul_zero]
      · rw [show j = d by omega, sub_self, zero_mul]
  · rw [glOperator_diag_second_apply, hx j hj, mul_zero]
def binaryFormsSetting : HidaSetting K (binaryFormCoords K d) Unit (Fin 1) where
  E a b := (glOperatorOnSequences K y d a b).restrict (glOperator_preserves_binaryFormCoords K y d a b)
  comm a b c e := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    have h := congrArg (fun T : Module.End K (ℕ → K) => T x.1) (glOperator_commutator K y d a b c e)
    by_cases h1 : b = c <;> by_cases h2 : e = a <;> simpa [h1, h2] using h
  W := (binaryFormCoords K 0).comap (binaryFormCoords K d).subtype
  w := ((y + d : ℕ) : K)
  kill α a u hu := by
    refine Subtype.ext (funext fun j => ?_)
    change glOperatorOnSequences K y d (Sum.inl α) (Sum.inr a) u.1 j = 0
    rw [glOperator_raising_apply, show u.1 (j + 1) = 0 from hu (j + 1) (by omega), mul_zero]
  scal α β u hu := by
    rw [if_pos (Subsingleton.elim α β)]
    refine Subtype.ext (funext fun j => ?_)
    change glOperatorOnSequences K y d (Sum.inl α) (Sum.inl β) u.1 j = ((y + d : ℕ) : K) * u.1 j
    rw [glOperator_diag_first_apply]
    rcases j with _ | j
    · simp
    · rw [show u.1 (j + 1) = 0 from hu (j + 1) (by omega), mul_zero, mul_zero]
  stab b b' u hu := by
    intro j hj
    change glOperatorOnSequences K y d (Sum.inr b) (Sum.inr b') u.1 j = 0
    rw [glOperator_diag_second_apply, show u.1 j = 0 from hu j hj, mul_zero]
end Inst
section Inst2
variable (K : Type) [Field K] [CharZero K] (y d : ℕ)
def binaryFormMonomial (j : ℕ) : binaryFormCoords K d :=
  ⟨fun i => if i = j ∧ j ≤ d then 1 else 0, by
    intro i hi
    change (if i = j ∧ j ≤ d then (1 : K) else 0) = 0
    rw [if_neg]; omega⟩
theorem binaryFormMonomial_apply (j i : ℕ) : (binaryFormMonomial K d j).1 i = if i = j ∧ j ≤ d then 1 else 0 := rfl
def inverseBinomialCoeff (j : ℕ) : K := ∏ i ∈ Finset.range j, ((i : K) + 1) / ((d : K) - i)
def binaryFormPairing : LinearMap.BilinForm K (binaryFormCoords K d) :=
  ∑ j ∈ Finset.range (d + 1), inverseBinomialCoeff K d j • LinearMap.BilinForm.linMulLin
    (LinearMap.proj j ∘ₗ (binaryFormCoords K d).subtype) (LinearMap.proj j ∘ₗ (binaryFormCoords K d).subtype)
theorem monomial_zero_mem_highestWeight_space : binaryFormMonomial K d 0 ∈ (binaryFormsSetting K y d).W := by
  intro i hi
  change (binaryFormMonomial K d 0).1 i = 0
  rw [binaryFormMonomial_apply, if_neg (by omega)]
end Inst2
section Inst3
variable (K : Type) [Field K] [CharZero K] (y d : ℕ)
def highestWeightVector : (binaryFormsSetting K y d).W := ⟨binaryFormMonomial K d 0, monomial_zero_mem_highestWeight_space K y d⟩
def singletonWord : Fin 1 → Fin 1 × Unit := fun _ => (0, ())
end Inst3
section Inst4
variable (K : Type) [Field K] [CharZero K] (y d : ℕ)
def binaryForms_grading : (Unit ⊕ Fin 1 → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ => ℤ) (Sum.inl ())
def binaryForms_highestWeight : Unit ⊕ Fin 1 → ℤ := Sum.elim (fun _ => (y : ℤ) + d) (fun _ => (y : ℤ))
def binaryForms_firstDepthWeight : Unit ⊕ Fin 1 → ℤ := Sum.elim (fun _ => (y : ℤ) + d - 1) (fun _ => (y : ℤ) + 1)
variable (O : Type) [CommRing O] [Algebra O K]
end Inst4
end Formalism.CohomologicalDescent.BinaryFormsExample


