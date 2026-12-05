-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.forgetSupport_bijective_of_finite_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:46:45.294579+00:00
-- url     : https://prove2.me/submissions/b5800e7b-2d8d-4498-8bcc-ae633c00b03c

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction
import Definitions.hex_32.hex_e0.Def_WeilConjectures_CurveTrace_HcCoeffHeavy2
import Theorems.hex_2d.hex_cb.Thm_WeilConjectures_CurveTrace_Trace_excisionOpenComplex_shortExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.forgetSupport_bijective_of_finite_boundary`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale TopologicalSpace
open WeilConjectures.Etale
open WeilConjectures.CurveTrace (equivOfSubsingleton subsingleton_H_succ_of_isFinite)
open WeilConjectures.CurveTrace.Trace (excisionOpenComplex excisionOpenComplex_shortExact)

namespace WeilConjectures.CurveTrace.Nonreduced

open WeilConjectures.Etale.CurveCd

/-- Forgetting supports is bijective in degree two when the boundary is finite -/
theorem _root_.solution {k : Type} [Field k] [IsSepClosed k]
    {X P Z : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (i : Z ⟶ P) [IsClosedImmersion i]
    (hcompl : Set.range i.base = (Set.range j.base)ᶜ)
    (c : P ⟶ Spec (.of k)) [IsFinite (i ≫ c)] (n : ℕ) [IsIso (muRestriction j n)] :
    Function.Bijective (forgetSupport j n) := by
  let F := mu P n
  let S := excisionOpenComplex i j hcompl F
  have vanish (q : ℕ) : Subsingleton (S.X₃.H (q + 1)) := by
    have := subsingleton_H_succ_of_isFinite (i ≫ c) ((smallEtalePullback i).obj F) q
    exact (HClosedEquiv i _ (q + 1)).toEquiv.subsingleton
  let e := equivOfSubsingleton (excisionOpenComplex_shortExact i j hcompl F) 0 (vanish 0) (vanish 1)
  let a := (shriek j).map ((asIso (muRestriction j n)).inv ≫ ((restrIsoPullback j).app F).inv)
  have ha : Function.Bijective (Sheaf.H.map a 2) :=
    ConcreteCategory.bijective_of_isIso ((Sheaf.functorH (smallEtaleSiteTopology P) 2).map a)
  have he : Function.Bijective (Sheaf.H.map S.f 2) := e.bijective
  change Function.Bijective (Sheaf.H.map (a ≫ S.f) 2)
  have h : (⇑(Sheaf.H.map (a ≫ S.f) 2) : _ → _) =
      (Sheaf.H.map S.f 2) ∘ (Sheaf.H.map a 2) :=
    funext fun x => Sheaf.H.map_comp_apply (n := 2) a S.f x
  rw [h]
  exact he.comp ha

end WeilConjectures.CurveTrace.Nonreduced
end

end
