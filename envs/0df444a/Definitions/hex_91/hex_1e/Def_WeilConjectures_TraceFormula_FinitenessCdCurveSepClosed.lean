-- Prove2me | Definitions.hex_91.hex_1e.Def_WeilConjectures_TraceFormula_FinitenessCdCurveSepClosed
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurveSepClosed
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:53:46.990283+00:00
-- url     : https://prove2.me/theorems/911e4747-c572-58b2-9951-653af61b7878
-- title:
--   Generic points under base change to the algebraic closure
-- statement:
--   For a proper, smooth, geometrically integral curve $X$ over a separably closed $\kappa$, if $X_{\bar\kappa}$ is integral then its generic point maps to the generic point of $X$ (`fst_genericPoint`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_84.hex_b7.Def_WeilConjectures_HigherDirectImage_CurveRadIntClosure
import Definitions.hex_82.hex_9c.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic points under base change to the algebraic closure -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Res

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {κ : Type} [Field κ] [IsSepClosed κ] {X : Scheme.{0}} [IsIntegral X]
  (cκ : X ⟶ Spec (CommRingCat.of κ)) [IsProper cκ] [SmoothOfRelativeDimension 1 cκ]
  [GeometricallyIntegral cκ]

lemma fst_genericPoint [AlgebraicGeometry.IsIntegral (pullback cκ (specBar κ))] :
    pullback.fst cκ (specBar κ) (genericPoint (pullback cκ (specBar κ) : Scheme.{0})) = genericPoint X := by
  have hs : Function.Surjective (pullback.fst cκ (specBar κ)) :=
    (inferInstance : Surjective (pullback.fst cκ (specBar κ))).surj
  have hgen : IsGenericPoint (pullback.fst cκ (specBar κ) (genericPoint (pullback cκ (specBar κ) : Scheme.{0})))
      (⊤ : Set X) := by
    change closure {_} = ⊤
    refine Set.eq_univ_of_univ_subset fun x _ ↦ ?_
    obtain ⟨y, rfl⟩ := hs x
    have hy : y ∈ closure {genericPoint (pullback cκ (specBar κ) : Scheme.{0})} := by
      rw [(genericPoint_spec (pullback cκ (specBar κ) : Scheme.{0})).def]
      trivial
    have := image_closure_subset_closure_image (pullback.fst cκ (specBar κ)).continuous
      ⟨y, hy, rfl⟩
    simpa using this
  exact hgen.eq (genericPoint_spec X)

end WeilConjectures.TraceFormula.Finiteness


