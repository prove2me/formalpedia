-- Prove2me | Definitions.hex_a3.hex_35.Def_WeilConjectures_Etale_TraceFlatShriekFiniteGraph
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteGraph
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:13:02.13104+00:00
-- url     : https://prove2.me/theorems/a33513bf-4b93-53dc-a97e-b72648fedc80
-- title:
--   The graph of an étale map into a finite cover
-- statement:
--   For $a:V\to C$ and $f:C\to X$: `finiteShriekGraphScheme` $=V\times_XC$ with projections `finiteShriekGraphLeft`, `finiteShriekGraphRight`, and `finiteShriekGraph`: the graph $V\to V\times_XC$ of $a$. For $f$ finite the graph is a closed immersion; for $a$ and $f\circ a$ étale it is étale; both together make it an open immersion (instances).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4e.hex_7d.Def_WeilConjectures_Etale_ShriekFiniteEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The graph of an étale map into a finite cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) (f : C ⟶ X)

/-- The fibre product `V ×_X C` along `a ≫ f` and `f`. -/
abbrev finiteShriekGraphScheme := pullback (a ≫ f) f
/-- The projection `V ×_X C → V`. -/
abbrev finiteShriekGraphLeft : finiteShriekGraphScheme a f ⟶ V := pullback.fst (a ≫ f) f
/-- The projection `V ×_X C → C`. -/
abbrev finiteShriekGraphRight : finiteShriekGraphScheme a f ⟶ C := pullback.snd (a ≫ f) f

/-- The graph `V → V ×_X C` of `a`. -/
def finiteShriekGraph : V ⟶ finiteShriekGraphScheme a f :=
  pullback.lift (𝟙 V) a (by simp)

@[simp, reassoc]
lemma finiteShriekGraph_left : finiteShriekGraph a f ≫ finiteShriekGraphLeft a f = 𝟙 V :=
  pullback.lift_fst _ _ _

@[simp, reassoc]
lemma finiteShriekGraph_right : finiteShriekGraph a f ≫ finiteShriekGraphRight a f = a :=
  pullback.lift_snd _ _ _

/-- For finite `f` the graph is a closed immersion. Registered as an instance. -/
instance instIsClosedImmersionFiniteShriekGraphOfIsFinite [IsFinite f] : IsClosedImmersion (finiteShriekGraph a f) := by
  have : IsClosedImmersion (finiteShriekGraph a f ≫ finiteShriekGraphLeft a f) := by
    rw [finiteShriekGraph_left]
    infer_instance
  exact IsClosedImmersion.of_comp (finiteShriekGraph a f) (finiteShriekGraphLeft a f)

/-- For étale `a` and `a ≫ f` the graph is étale. Registered as an instance. -/
instance instEtaleFiniteShriekGraphOfCompScheme [Etale a] [Etale (a ≫ f)] : Etale (finiteShriekGraph a f) := by
  have : Etale (finiteShriekGraph a f ≫ finiteShriekGraphRight a f) := by
    rw [finiteShriekGraph_right]
    infer_instance
  exact Etale.of_comp (finiteShriekGraph a f) (finiteShriekGraphRight a f)

/-- The graph is an open immersion. Registered as an instance. -/
instance instIsOpenImmersionFiniteShriekGraphOfIsFiniteOfEtaleCompScheme [IsFinite f] [Etale a] [Etale (a ≫ f)] : IsOpenImmersion (finiteShriekGraph a f) :=
  IsOpenImmersion.of_flat_of_mono _

end WeilConjectures.Etale.TraceFlat


