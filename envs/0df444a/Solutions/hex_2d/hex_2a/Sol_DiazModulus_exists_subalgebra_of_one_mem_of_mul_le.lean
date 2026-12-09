-- Prove2me | solution 1 for DiazModulus.exists_subalgebra_of_one_mem_of_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:35:12.601461+00:00
-- url     : https://prove2.me/submissions/f1ba41ec-ed8e-45f2-9f43-e03a86b80d06

import Mathlib

open Polynomial

namespace DiazModulus

/-- A subspace containing `1` and closed under products is a subalgebra (Steps 4, 5). -/
theorem exists_subalgebra_of_one_mem_of_mul_le {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] (T : Submodule k A)
    (h1 : (1 : A) ∈ T) (hT : T * T ≤ T) :
    ∃ B : Subalgebra k A, Subalgebra.toSubmodule B = T := by
  refine ⟨{ carrier := T
            mul_mem' := fun ha hb => hT (Submodule.mul_mem_mul ha hb)
            one_mem' := h1
            add_mem' := fun ha hb => T.add_mem ha hb
            zero_mem' := T.zero_mem
            algebraMap_mem' := fun r => by
              rw [Algebra.algebraMap_eq_smul_one]
              exact T.smul_mem r h1 }, ?_⟩
  ext x
  rfl

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] (T : Submodule k A)
    (h1 : (1 : A) ∈ T) (hT : T * T ≤ T) :
    ∃ B : Subalgebra k A, Subalgebra.toSubmodule B = T :=
  DiazModulus.exists_subalgebra_of_one_mem_of_mul_le T h1 hT
