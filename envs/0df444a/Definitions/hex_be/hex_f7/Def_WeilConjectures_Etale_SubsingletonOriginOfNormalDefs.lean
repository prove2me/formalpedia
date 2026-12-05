-- Prove2me | Definitions.hex_be.hex_f7.Def_WeilConjectures_Etale_SubsingletonOriginOfNormalDefs
-- name    : WeilConjectures_Etale_SubsingletonOriginOfNormalDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:35:14.865772+00:00
-- url     : https://prove2.me/theorems/bef7bd1c-c0f5-516f-a5f5-b16e146e7126
-- title:
--   Vanishing of cohomology of the henselized affine line over a separably closed field
-- statement:
--   `NormalHHyp n Λ v` is the statement: for every noetherian, integrally closed, strictly henselian local domain $A'$, every separably closed field $K$ with an injective map $\varphi:A'\to K$ such that $K$ is algebraic over $\varphi(A')$, $n$ invertible in $A'$, and every finite $A'$-subalgebra of $K$ having finite normalization, the group $H^v\big(\operatorname{Spec}(A'\{t\}\otimes_{A'}K)_{\mathrm{et}},\Lambda\big)$ has at most one element, where $A'\{t\}$ is the henselization of $A'[t]$ at $(\mathfrak m,t)$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Section 2, reduction of the local acyclicity in degree one to Propositions 2.2 and 2.3, pp. 58–60 (PDF pp. 63–65). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 b), p. 79 (PDF p. 95). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e5.hex_bf.Def_WeilConjectures_PoincareDuality_AcycLocalUnits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing of cohomology of the henselized affine line over a separably closed field -/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.PoincareDuality.Normalization WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- Vanishing of `H^v(Spec(A'{t} ⊗ K), Λ)` for strictly henselian normal noetherian `A'` and algebraic separably closed `K`. -/
def NormalHHyp (n : ℕ) (Λ : Ab.{1}) (v : ℕ) : Prop :=
  ∀ (A' : Type) [CommRing A'] [IsDomain A'] [IsIntegrallyClosed A'] [HenselianLocalRing A']
    [IsSepClosed (ResidueField A')] [IsNoetherianRing A'] (K : Type) [Field K] [IsSepClosed K]
    (φ : A' →+* K),
    Function.Injective φ → IsAlgOver φ → IsUnit (n : A') →
      (letI := φ.toAlgebra; ∀ S : Subalgebra A' K, Module.Finite A' S → FiniteNormalization S) →
      letI := (tBase A' (maximalIdeal A')).toAlgebra; letI := φ.toAlgebra
      Subsingleton (SmallEtaleCohomology (Spec (.of (THens A' (maximalIdeal A') ⊗[A'] K)))
        (const (Spec (.of (THens A' (maximalIdeal A') ⊗[A'] K))) Λ) v)

end WeilConjectures.Etale


