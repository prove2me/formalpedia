-- Prove2me | Definitions.hex_79.hex_eb.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidPushHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMidPushHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:46.692255+00:00
-- url     : https://prove2.me/theorems/79eb6e52-0565-5eb1-b6fc-1c81f8e505be
-- title:
--   Extension by zero commutes with finite pushforward: the isomorphism
-- statement:
--   `shriekPushforwardMap` is an isomorphism (`isIso_shriekPushforwardMap`), giving `shriekPushforwardIso`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_c7.hex_46.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidPush

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero commutes with finite pushforward: the isomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section OpenClosed

variable {U Z X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
  (hcov : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range i)

end OpenClosed

section Push

variable {U Z X X'' : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
  [IsEmpty ↑(pullback j i)] (hcov : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range i)
  (f : X'' ⟶ X) [IsFinite f]

include hcov in

theorem isIso_shriekPushforwardMap (N : SmallEtaleAbelianSheaf (pullback j f)) :
    IsIso (shriekPushforwardMap j f N) := by
  refine isIso_of_restr_of_pullback j i hcov _ ?_ ?_
  ·
    have h : (shriekAdj j).unit.app _ ≫ (restr j).map (shriekPushforwardMap j f N) =
        (smallEtalePushforward (fp j f)).map ((shriekAdj (jpp j f)).unit.app N) ≫
          (restrPushforwardIso j f).inv.app ((shriek (jpp j f)).obj N) :=
      ((shriekAdj j).homEquiv_unit _ _ (shriekPushforwardMap j f N)).symm.trans
        (Equiv.apply_symm_apply _ _)
    have : IsIso ((smallEtalePushforward (fp j f)).map ((shriekAdj (jpp j f)).unit.app N) ≫
        (restrPushforwardIso j f).inv.app ((shriek (jpp j f)).obj N)) := inferInstance
    rw [← h] at this
    exact IsIso.of_isIso_comp_left ((shriekAdj j).unit.app _) _
  ·
    have hs : IsZero ((smallEtalePullback i).obj
        ((shriek j).obj ((smallEtalePushforward (fp j f)).obj N))) :=
      isZero_pullback_shriek j i _
    have ht : IsZero ((smallEtalePullback i).obj
        ((smallEtalePushforward f).obj ((shriek (jpp j f)).obj N))) := by
      refine IsZero.of_iso ?_ ((bcIso (IsPullback.of_hasPullback f i)).app _)
      exact (smallEtalePushforward (pullback.snd f i)).map_isZero
        (isZero_pullback_shriek (jpp j f) (ipp i f) N)
    exact ⟨⟨0, hs.eq_of_src _ _, ht.eq_of_src _ _⟩⟩

/-- `j_! (f_U)_* N ≅ f_* (j'')_! N` for `f` finite. -/
def shriekPushforwardIso (N : SmallEtaleAbelianSheaf (pullback j f)) :
    (shriek j).obj ((smallEtalePushforward (fp j f)).obj N) ≅
      (smallEtalePushforward f).obj ((shriek (jpp j f)).obj N) :=
  haveI := isIso_shriekPushforwardMap j i hcov f N
  asIso (shriekPushforwardMap j f N)

end Push

end WeilConjectures.TraceFormula.Finiteness


