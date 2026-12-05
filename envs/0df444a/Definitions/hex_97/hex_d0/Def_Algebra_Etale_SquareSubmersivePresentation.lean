-- Prove2me | Definitions.hex_97.hex_d0.Def_Algebra_Etale_SquareSubmersivePresentation
-- name    : Algebra_Etale_SquareSubmersivePresentation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:03.706314+00:00
-- url     : https://prove2.me/theorems/97d0f1c2-8894-55fa-a30c-a8e0d208fb2c
-- title:
--   Étale algebras have square presentations with invertible Jacobian
-- statement:
--   Let $A$ be an étale $R$-algebra. `Algebra.Etale.squareSubmersivePresentation R A` chooses $n\in\mathbb N$ and a submersive presentation $A=R[x_1,\dots,x_n]/(f_1,\dots,f_n)$ (the Jacobian $\det(\partial f_j/\partial x_i)$ is invertible in $A$) whose relations are indexed by the variables themselves (the relation-to-variable map is the identity).
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.2 (tag 00U9), p. 382. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale algebras have square presentations with invertible Jacobian -/

set_option autoImplicit false

noncomputable section

universe u v

/-- A presentation of an étale algebra with as many relations as variables and invertible Jacobian, with relations indexed by the variables. -/
def Algebra.Etale.squareSubmersivePresentation
    (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.Etale R A] :
    Σ n : ℕ, {P : Algebra.SubmersivePresentation R A (Fin n) (Fin n) //
      P.map = _root_.id} := by
  classical
  have hStd : Algebra.IsStandardSmoothOfRelativeDimension 0 R A :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  choose V E hE hV P hDim using hStd.out
  letI finiteRelations : Finite E := hE
  letI finiteVariables : Finite V := hV
  letI fintypeRelations : Fintype E := Fintype.ofFinite E
  have hCardBound : Nat.card E ≤ Nat.card V :=
    P.card_relations_le_card_vars_of_isFinite
  change Nat.card V - Nat.card E = 0 at hDim
  have hCard : Nat.card E = Nat.card V := by omega
  have hBijective : Function.Bijective P.map :=
    (Nat.bijective_iff_injective_and_card P.map).mpr ⟨P.map_inj, hCard⟩
  let eMap : E ≃ V := Equiv.ofBijective P.map hBijective
  let eFin : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let Q := P.reindex (eFin.trans eMap) eFin
  refine ⟨Fintype.card E, Q, ?_⟩
  funext i
  change eFin.symm (eMap.symm (P.map (eFin i))) = i
  change eFin.symm (eMap.symm (eMap (eFin i))) = i
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]


