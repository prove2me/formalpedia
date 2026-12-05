-- Prove2me | Definitions.hex_a3.hex_44.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponentTransition
-- name    : WeilConjectures_PoincareDuality_TraceFKGeneratorComponentTransition
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:30:11.15702+00:00
-- url     : https://prove2.me/theorems/a3443e28-d47f-55f6-9e83-fd3d42ce739d
-- title:
--   Generator sheaves split over connected components
-- statement:
--   For $a:V\to U$ étale with $V$ locally noetherian, the generator sheaf of $V$ is the coproduct of those of its connected components.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_89.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponents
import Definitions.hex_ee.hex_2f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionSection

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generator sheaves split over connected components -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.PoincareDuality.TraceFK

variable {U V : Scheme.{0}} (a : V ⟶ U) [Etale a] [IsLocallyNoetherian V]

/-- The source of `a` is locally noetherian. Registered as an instance. -/
private instance generatorEtale_locallyNoetherian : IsLocallyNoetherian (Scheme.Etale.mk a).left :=
  inferInstanceAs (IsLocallyNoetherian V)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The inclusion of a connected component of `V`. -/
private abbrev componentInclusion (c : _root_.ConnectedComponents V) :
    (generatorComponent (Scheme.Etale.mk a) c).left ⟶ V :=
  (generatorComponentι (Scheme.Etale.mk a) c).left

/-- The inclusion of a connected component is étale. -/
private instance componentInclusion_etale (c : _root_.ConnectedComponents V) :
    Etale (componentInclusion a c) := by
  have : Etale (componentInclusion a c ≫ a) :=
    (generatorComponent (Scheme.Etale.mk a) c).prop
  exact Etale.of_comp (componentInclusion a c) a

/-- The map from the generator sheaf of a component to that of `V`. -/
def generatorComponentTransition (N : ℕ) (c : _root_.ConnectedComponents V) :
    genSheaf (generatorComponent (Scheme.Etale.mk a) c) N ⟶ genSheaf (Scheme.Etale.mk a) N :=
  genTransition a (componentInclusion a c) (zmodAb N)

/-- The generator sheaf of `V` is the coproduct of those of its components. -/
def isColimit_nativeGenComponents (N : ℕ) :
    IsColimit (Cofan.mk (genSheaf (Scheme.Etale.mk a) N) (generatorComponentTransition a N)) :=
  isColimit_genDisjointCofan (generatorComponentι (Scheme.Etale.mk a))
    (generatorComponent_cover (Scheme.Etale.mk a))
    (generatorComponent_mono (Scheme.Etale.mk a))
    (generatorComponent_disjoint (Scheme.Etale.mk a)) N (generatorComponentTransition a N)
    (fun c ↦ genTransition_eSec a (componentInclusion a c) N)

end WeilConjectures.PoincareDuality.TraceFK


