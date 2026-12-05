-- Prove2me | Definitions.hex_6a.hex_c1.Def_WeilConjectures_CurveTrace_PerfectCompactSupportFunctor
-- name    : WeilConjectures_CurveTrace_PerfectCompactSupportFunctor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:20:27.851523+00:00
-- url     : https://prove2.me/theorems/6ac14dd5-3f64-5bf3-8569-52d9faf4f682
-- title:
--   The Hom complex out of a single object
-- statement:
--   `homSingleIso A K`: the Hom complex from $A$ placed in degree $0$ to $K$ is $\operatorname{Hom}(A,K^\bullet)$ termwise.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Hom complex out of a single object -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.CompactSupportModel

section General

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The Hom complex out of a single object as the termwise Hom complex. -/
def homSingleIso (A : C) (K : CochainComplex C ℤ) :
    CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj A) K ≅
      ((preadditiveCoyoneda.obj (op A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (CochainComplex.HomComplex.Cochain.fromSingleEquiv
      (X := A) (K := K) (zero_add q)).toAddCommGrpIso) (by
      intro q r _
      ext x
      obtain ⟨f, rfl⟩ := CochainComplex.HomComplex.Cochain.fromSingleMk_surjective x q
        (zero_add q)
      change (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add q))
          (CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add q)) ≫ K.d q r =
        (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add r))
          (CochainComplex.HomComplex.δ q r
            (CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add q)))
      rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk f (zero_add q) r r
        (zero_add r)]
      simp)

end General

variable {X : Scheme.{0}}

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

end WeilConjectures.CurveTrace.CompactSupportModel


