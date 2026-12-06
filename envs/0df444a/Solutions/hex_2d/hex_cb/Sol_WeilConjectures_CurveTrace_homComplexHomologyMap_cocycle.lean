-- Prove2me | solution 1 for WeilConjectures.CurveTrace.homComplexHomologyMap_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:45:28.217115+00:00
-- url     : https://prove2.me/submissions/d4c296a0-8d37-4681-bb88-29fddbbd0a15

import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.homComplexHomologyMap_cocycle`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u u'
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D]
  {K L : CochainComplex C ℤ} {K' L' : CochainComplex D ℤ}
  (f : HomComplex K L ⟶ HomComplex K' L') (q : ℤ)
  (z : Cocycle K L q) (w : Cocycle K' L' q)
  (hf : (f.f q).hom z.1 = w.1)

include hf in
/-- A map of Hom complexes sending a cocycle to a cocycle sends its class to the class -/
theorem _root_.solution :
    homologyAddEquiv K' L' q
        (HomologicalComplex.homologyMap f q ((homologyAddEquiv K L q).symm (.mk z))) =
      CohomologyClass.mk w := by
  let A := leftHomologyData K L q
  let B := leftHomologyData K' L' q
  let φ := (HomologicalComplex.shortComplexFunctor Ab.{v} (ComplexShape.up ℤ) q).map f
  let κ := ShortComplex.cyclesMap' φ A B
  let η := ShortComplex.leftHomologyMap' φ A B
  have hk : κ z = w := by
    apply Cocycle.ext
    have ht := ConcreteCategory.congr_hom (ShortComplex.cyclesMap'_i φ A B) z
    change (κ z).1 = (f.f q).hom z.1 at ht
    exact ht.trans hf
  have hπ := ConcreteCategory.congr_hom (ShortComplex.leftHomologyπ_naturality' φ A B) z
  change η (.mk z) = CohomologyClass.mk (κ z) at hπ
  rw [hk] at hπ
  have ht := ConcreteCategory.congr_hom (A.leftHomologyIso_inv_naturality φ B) (CohomologyClass.mk z)
  change HomologicalComplex.homologyMap f q (A.homologyIso.inv (.mk z)) =
    B.homologyIso.inv (η (.mk z)) at ht
  change B.homologyIso.hom (HomologicalComplex.homologyMap f q (A.homologyIso.inv (.mk z))) = .mk w
  rw [ht, hπ, ← CategoryTheory.comp_apply, Iso.inv_hom_id]
  rfl

end WeilConjectures.CurveTrace
end

end
