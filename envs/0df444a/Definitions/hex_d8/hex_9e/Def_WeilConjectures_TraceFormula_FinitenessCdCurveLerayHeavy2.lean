-- Prove2me | Definitions.hex_d8.hex_9e.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:27.54612+00:00
-- url     : https://prove2.me/theorems/d89e8692-0dfe-5bbc-bde5-39879eb71ca5
-- title:
--   Tsen's theorem for finite extensions of the function field of a curve
-- statement:
--   For $X$ a curve over an algebraically closed $k$ with $k(X)$ finite over $k(t)$, and $L/k(X)$ finite, $H^{i+1}(\operatorname{Spec}L,\mathbb G_m)=0$ for all $i$ (`tsen_finite`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 67.12 (tag 03RG), p. 109 ($H^q(\operatorname{Spec}K,\mathbb G_m)=0$ for $q\ge1$, $K$ of transcendence degree 1 over an algebraically closed field). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_86.hex_b8.Def_WeilConjectures_Etale_TsenEtaleHeavy
import Definitions.hex_50.hex_26.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Tsen's theorem for finite extensions of the function field of a curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} [IsIntegral X]

variable {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

section Leray

variable [IsAlgClosed k] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

omit [SmoothOfRelativeDimension 1 c] [IsAlgClosed k] in

lemma tsen_finite [IsAlgClosed k] (L : Type) [Field L] [Algebra X.functionField L]
    [FiniteDimensional X.functionField L] (i : ℕ) : Subsingleton ((Gm (SpecK L)).H (i + 1)) := by
  letI : Algebra (RatFunc k) L :=
    ((algebraMap X.functionField L).comp (algebraMap (RatFunc k) X.functionField)).toAlgebra
  haveI : IsScalarTower (RatFunc k) X.functionField L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : FiniteDimensional (RatFunc k) L := Module.Finite.trans X.functionField L
  exact H_Gm_subsingleton k L i

variable (ℓ : ℕ) [Fact ℓ.Prime] {ζ : X.functionField} (hζ : IsPrimitiveRoot ζ ℓ)

attribute [local instance] Ext.subsingleton_of_injective

end Leray

end WeilConjectures.TraceFormula.Finiteness


