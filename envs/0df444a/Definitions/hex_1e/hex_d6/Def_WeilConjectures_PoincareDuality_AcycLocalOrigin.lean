-- Prove2me | Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin
-- name    : WeilConjectures_PoincareDuality_AcycLocalOrigin
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:13.538252+00:00
-- url     : https://prove2.me/theorems/1ed6bf4c-74ce-5c41-9058-eebeb19dd7fe
-- title:
--   The henselization of A[X] along (I, X)
-- statement:
--   `TensorConnected φ ψ`: $O\otimes_RL$ has no nontrivial idempotent; `IsAlgOver φ`: $K$ is algebraic over $A$; `tIdeal A I` $=(I,X)$, `THens A I` the henselization of $A[X]$ along it and `tBase` the map from $A$.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé XV (M. Artin), Notation 2.3 and Corollaire 2.4, p. 127 (PDF p. 134): A{t}, the henselization of A[t] at (rad A, t), and A'{t} ≅ A' ⊗_A A{t} for A' finite over A. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_c0.Def_WeilConjectures_Etale_HenselianIdemFinite
import Definitions.hex_27.hex_6d.Def_WeilConjectures_Etale_PairHenselizationLiftOut

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The henselization of A[X] along (I, X) -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale.Henselization WeilConjectures.Etale

/-- `O ⊗[R] L` has no idempotent other than 0 and 1. -/
def TensorConnected {R O L : Type} [CommRing R] [CommRing O] [CommRing L] (φ : R →+* O)
    (ψ : R →+* L) : Prop :=
  letI := φ.toAlgebra; letI := ψ.toAlgebra
  ∀ m : O ⊗[R] L, IsIdempotentElem m → m = 0 ∨ m = 1

/-- Every element of `K` becomes integral over `A` after multiplication by a nonzero image. -/
def IsAlgOver {A K : Type} [CommRing A] [Field K] (φ : A →+* K) : Prop :=
  ∀ x : K, ∃ c : A, φ c ≠ 0 ∧ φ.IsIntegralElem (φ c * x)

section THens

variable (A : Type) [CommRing A] (I : Ideal A)

/-- The ideal `(I, X)` of `A[X]`. -/
def tIdeal : Ideal A[X] := I.map C ⊔ Ideal.span {X}

/-- The henselization of `A[X]` along `(I, X)`. -/
abbrev THens : Type := ↑(pairHenselization (tIdeal A I))

/-- The map from `A` to `THens A I`. -/
def tBase : A →+* THens A I := (algebraMap A[X] (THens A I)).comp C

end THens

end WeilConjectures.PoincareDuality.AcycLocal


