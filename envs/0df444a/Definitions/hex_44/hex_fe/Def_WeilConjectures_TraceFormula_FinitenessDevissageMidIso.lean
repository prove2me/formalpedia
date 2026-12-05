-- Prove2me | Definitions.hex_44.hex_fe.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIso
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMidIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T17:59:57.887496+00:00
-- url     : https://prove2.me/theorems/44fe20b0-e81f-5a52-83c1-3fbc49fe727a
-- title:
--   Base change of a closed subscheme and its complement
-- statement:
--   For a closed immersion $i_0:D\to X$ and $g:X'\to X$, every point of $X'$ lies over the complement or over $D$ (`cover_bc`), and the two base changes are disjoint (instance); `ringExpChar_eq_of_injective`: the exponential characteristic is preserved by injective ring maps.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_46.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidPush
import Definitions.hex_8a.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessNormalRadLoc
import Definitions.hex_fa.hex_67.Def_WeilConjectures_TraceFormula_FinitenessStratMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of a closed subscheme and its complement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section Compl

variable {X X' D : Scheme.{u}} (i0 : D ⟶ X) [IsClosedImmersion i0] (g : X' ⟶ X)

lemma cover_bc (x : X') :
    x ∈ Set.range (pullback.snd (jCompl i0) g) ∨ x ∈ Set.range (pullback.snd i0 g) := by
  rw [Scheme.Pullback.range_snd, Scheme.Pullback.range_snd]
  exact openCompl_cover i0 (g x)

/-- The base changes of `D` and of its complement do not meet. Registered as an instance. -/
instance isEmpty_bc : IsEmpty ↑(pullback (pullback.snd (jCompl i0) g) (pullback.snd i0 g)) := by
  refine ⟨fun w ↦ ?_⟩
  let u := pullback.fst (pullback.snd (jCompl i0) g) (pullback.snd i0 g) w
  let z := pullback.snd (pullback.snd (jCompl i0) g) (pullback.snd i0 g) w
  have h1 : pullback.snd (jCompl i0) g u = pullback.snd i0 g z := by
    simp only [u, z, ← Scheme.Hom.comp_apply, pullback.condition]
  have h2 : jCompl i0 (pullback.fst (jCompl i0) g u) = i0 (pullback.fst i0 g z) := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, h1,
      ← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
  obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ h2
  exact IsEmpty.false p

end Compl

lemma ringExpChar_eq_of_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) : ringExpChar S = ringExpChar R := by
  have : CharP S (ringChar R) := charP_of_injective_ringHom hf (ringChar R)
  rw [ringExpChar, ringExpChar, ringChar.eq S (ringChar R)]

end WeilConjectures.TraceFormula.Finiteness


