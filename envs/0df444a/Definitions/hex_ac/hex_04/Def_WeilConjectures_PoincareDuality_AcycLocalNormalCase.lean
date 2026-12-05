-- Prove2me | Definitions.hex_ac.hex_04.Def_WeilConjectures_PoincareDuality_AcycLocalNormalCase
-- name    : WeilConjectures_PoincareDuality_AcycLocalNormalCase
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:16.016771+00:00
-- url     : https://prove2.me/theorems/ac045905-de1b-579e-839e-7dbc32148e5e
-- title:
--   The ideal (I, X) of A[X]
-- statement:
--   Elements of `tIdeal A I` $=(I,X)$ evaluate at $0$ into $I$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5a.hex_67.Def_WeilConjectures_PoincareDuality_AcycLocalNormalization
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The ideal (I, X) of A[X] -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale.Henselization WeilConjectures.Etale WeilConjectures.PoincareDuality.Normalization

section THensTools

variable (A : Type) [CommRing A] (I : Ideal A)

lemma eval_zero_mem_of_mem_tIdeal {q : A[X]} (hq : q ∈ tIdeal A I) : q.eval 0 ∈ I := by
  have hle : tIdeal A I ≤ I.comap (Polynomial.evalRingHom 0) := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro i hi
      change (C i).eval 0 ∈ I
      rwa [eval_C]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change (X : A[X]).eval 0 ∈ I
      rw [eval_X]; exact I.zero_mem
  exact hle hq

lemma tIdeal_map_le : letI : Algebra A[X] A := (Polynomial.evalRingHom 0).toAlgebra
    (tIdeal A I).map (algebraMap A[X] A) ≤ I := by
  letI : Algebra A[X] A := (Polynomial.evalRingHom 0).toAlgebra
  rw [Ideal.map_le_iff_le_comap]
  intro q hq
  exact eval_zero_mem_of_mem_tIdeal A I hq

end THensTools

end WeilConjectures.PoincareDuality.AcycLocal


