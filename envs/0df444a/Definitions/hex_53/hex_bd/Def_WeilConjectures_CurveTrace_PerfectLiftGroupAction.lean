-- Prove2me | Definitions.hex_53.hex_bd.Def_WeilConjectures_CurveTrace_PerfectLiftGroupAction
-- name    : WeilConjectures_CurveTrace_PerfectLiftGroupAction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:55.49815+00:00
-- url     : https://prove2.me/theorems/53bde4d3-7d8e-5073-b02b-47be27aae4a3
-- title:
--   A monoid action on a complex by chain endomorphisms, as a complex of objects with action
-- statement:
--   Let $K$ be a homological complex in a category $\mathcal C$ and $\rho:G\to\operatorname{End}(K)$ a monoid action by chain maps.
--   - `complexTermAction K ρ i`: the induced action on the term $K_i$.
--   - `liftGroupAction K ρ`: the complex of objects with $G$-action (Mathlib's `Action C G`) with terms $K_i$ and differentials those of $K$.
--   - `forgetLiftGroupActionIso`: forgetting the action gives back $K$.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Action.Limits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A monoid action on a complex by chain endomorphisms, as a complex of objects with action -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace

variable {C : Type*} [Category* C] [Preadditive C]
  {I : Type*} {c : ComplexShape I} (K : HomologicalComplex C c)
  {G : Type} [Monoid G] (ρ : G →* End K)

/-- The action of `G` on the term `K.X i` induced by an action on the complex. -/
def complexTermAction (i : I) : G →* End (K.X i) :=
  ((HomologicalComplex.eval C c i).mapEnd K).comp ρ

/-- The complex of `G`-objects with terms `K.X i`. -/
def liftGroupAction : HomologicalComplex (Action C G) c where
  X i := ⟨K.X i, complexTermAction K ρ i⟩
  d i j := ⟨K.d i j, fun g => (ρ g).comm i j⟩
  shape i j h := Action.hom_ext _ _ (K.shape i j h)
  d_comp_d' i j k _ _ := Action.hom_ext _ _ (K.d_comp_d i j k)

/-- Forgetting the action of `liftGroupAction K ρ` gives `K`. -/
def forgetLiftGroupActionIso :
    (((Action.forget C G).mapHomologicalComplex c).obj (liftGroupAction K ρ)) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j _
    change 𝟙 (K.X i) ≫ K.d i j = K.d i j ≫ 𝟙 (K.X j)
    simp)

end WeilConjectures.CurveTrace


