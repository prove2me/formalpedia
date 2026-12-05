-- Prove2me | Definitions.hex_19.hex_d4.Def_WeilConjectures_Etale_IsUnramifiedAtIntegralClosureTensorAdjoinRootDefs
-- name    : WeilConjectures_Etale_IsUnramifiedAtIntegralClosureTensorAdjoinRootDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:32.468602+00:00
-- url     : https://prove2.me/theorems/19d4ee49-9af1-51a8-8fb6-9743bb8383c9
-- title:
--   The map from an integral extension to the integral closure in a base change
-- statement:
--   For $A$-algebras $B_A$ (integral over $A$), $L$ (a $B_A$-algebra) and $O$, `integralClosureTensorMap A BA L O` is the ring map $B_A\to$ (integral closure of $O$ in $O\otimes_AL$), $b\mapsto1\otimes b$; its image is integral since $b$ is integral over $A$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map from an integral extension to the integral closure in a base change -/

set_option autoImplicit false

open Polynomial TensorProduct IsLocalRing

namespace WeilConjectures.Etale

/-- The ring map `b ↦ 1 ⊗ b` from `B_A` to the integral closure of `O` in `O ⊗[A] L`. -/
noncomputable def integralClosureTensorMap (A BA L O : Type*) [CommRing A] [CommRing BA]
    [CommRing L] [CommRing O] [Algebra A BA] [Algebra A L] [Algebra BA L] [IsScalarTower A BA L]
    [Algebra A O] [Algebra.IsIntegral A BA] :
    BA →+* integralClosure O (O ⊗[A] L) :=
  ((Algebra.TensorProduct.includeRight (R := A) (A := O) (B := L)).toRingHom.comp
    (algebraMap BA L)).codRestrict (integralClosure O (O ⊗[A] L)) fun b => by
      have h1 : IsIntegral A (algebraMap BA L b) :=
        (Algebra.IsIntegral.isIntegral (R := A) b).map (IsScalarTower.toAlgHom A BA L)
      have h2 : IsIntegral A (Algebra.TensorProduct.includeRight (R := A) (A := O)
          (algebraMap BA L b)) := h1.map _
      exact h2.tower_top

end WeilConjectures.Etale


