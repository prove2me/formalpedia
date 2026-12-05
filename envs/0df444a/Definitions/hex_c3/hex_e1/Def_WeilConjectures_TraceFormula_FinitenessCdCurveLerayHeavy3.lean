-- Prove2me | Definitions.hex_c3.hex_e1.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy3
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:39.541961+00:00
-- url     : https://prove2.me/theorems/c3e1bd83-08e6-5b3f-90c7-b4abd4839cef
-- title:
--   Cohomological dimension of finite extensions of the function field
-- statement:
--   In the same setting, for $L/k(X)$ finite and a finite locally constant sheaf $N$ on $\operatorname{Spec}L$ killed by $\ell$, $H^{m+2}(\operatorname{Spec}L,N)=0$ (`cd_fieldExt`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 67.12 (tag 03RG), p. 109 ($H^q(\operatorname{Spec}K,\mathbb G_m)=0$ for $q\ge1$, $K$ of transcendence degree 1 over an algebraically closed field). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy2
import Definitions.hex_71.hex_3b.Def_WeilConjectures_TraceFormula_FinitenessCdFieldHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomological dimension of finite extensions of the function field -/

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

variable (ℓ : ℕ) [Fact ℓ.Prime] {ζ : X.functionField} (hζ : IsPrimitiveRoot ζ ℓ)

omit [SmoothOfRelativeDimension 1 c] in
include k hζ in

lemma cd_fieldExt (L : Type) [Field L] [Algebra X.functionField L]
    [FiniteDimensional X.functionField L] (N : SmallEtaleAbelianSheaf (SpecK L))
    (hN : IsFiniteLocallyConstant N) (hℓ : ℓ • 𝟙 N = 0) (m : ℕ) : Subsingleton (N.H (m + 2)) :=
  subsingleton_H_of_lcc_field L ℓ (hζ.map_of_injective (algebraMap X.functionField L).injective)
    (fun M _ _ _ i ↦ by
      letI : Algebra X.functionField M := ((algebraMap L M).comp (algebraMap _ L)).toAlgebra
      haveI : IsScalarTower X.functionField L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      haveI : FiniteDimensional X.functionField M := Module.Finite.trans L M
      exact tsen_finite (k := k) (X := X) M i) N hN hℓ m

attribute [local instance] Ext.subsingleton_of_injective

end Leray

end WeilConjectures.TraceFormula.Finiteness


