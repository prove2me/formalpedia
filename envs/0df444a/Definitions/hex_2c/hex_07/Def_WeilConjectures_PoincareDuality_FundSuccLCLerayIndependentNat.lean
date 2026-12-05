-- Prove2me | Definitions.hex_2c.hex_07.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayIndependentNat
-- name    : WeilConjectures_PoincareDuality_FundSuccLCLerayIndependentNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T09:56:44.281144+00:00
-- url     : https://prove2.me/theorems/2c07ea9d-d509-5b8f-a8fd-3942f04b59d3
-- title:
--   Independence of the compactification: setup
-- statement:
--   Preliminaries for comparing compactly supported pushforwards through two compactifications.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a5.hex_45.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayDominatedNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Independence of the compactification: setup -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Glue (isPullback_toImage_of_section)

namespace WeilConjectures.PoincareDuality.FundSucc.LC

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in
private theorem graph_rightSquare_of_id {K : Type} [Field K] {X P Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q)
    (h : j ≫ p = ((𝟙 X) ≫ k) ≫ q) :
    let G := lerayCompactificationGraph w j p k q (𝟙 X) hp hq h
    IsPullback G.u (𝟙 X) G.b k := by
  let i := pullback.lift j ((𝟙 X) ≫ k) h
  have hi₁ : i ≫ pullback.fst p q = j := pullback.lift_fst _ _ _
  have hi₂' : i ≫ pullback.snd p q = (𝟙 X) ≫ k := pullback.lift_snd _ _ _
  have hi₂ : i ≫ pullback.snd p q = k := hi₂'.trans (Category.id_comp k)
  have : IsImmersion i := by
    have : IsImmersion (i ≫ pullback.fst p q) := by rw [hi₁]; infer_instance
    exact IsImmersion.of_comp i (pullback.fst p q)
  have : IsProper (pullback.snd p q) := MorphismProperty.pullback_snd _ _ inferInstance
  change IsPullback i.toImage (𝟙 X) (i.imageι ≫ pullback.snd p q) k
  exact isPullback_toImage_of_section i (pullback.snd p q) k hi₂

end WeilConjectures.PoincareDuality.FundSucc.LC


