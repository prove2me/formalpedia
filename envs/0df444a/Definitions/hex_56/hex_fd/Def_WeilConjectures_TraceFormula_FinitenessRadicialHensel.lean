-- Prove2me | Definitions.hex_56.hex_fd.Def_WeilConjectures_TraceFormula_FinitenessRadicialHensel
-- name    : WeilConjectures_TraceFormula_FinitenessRadicialHensel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:07:08.558185+00:00
-- url     : https://prove2.me/theorems/56fd2c99-8727-5e26-ae24-a797dd07242d
-- title:
--   Universal homeomorphisms of strict henselizations
-- statement:
--   Here `psi g s'` is the morphism $\operatorname{Spec}\mathcal O^{sh}_{s'}\to\operatorname{Spec}\mathcal O^{sh}_{g\circ s'}$ of strict henselizations induced by $g:X'\to X$ at a geometric point $s'$, and `rho g s'` the ring map. `PsiUnivHomeoHyp g`: for every separably closed geometric point $s'$, `psi g s'` is integral, universally injective and surjective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c0.hex_d5.Def_WeilConjectures_Etale_BaseChangeEtale
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Universal homeomorphisms of strict henselizations -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

section Sandwich

variable {N : ℕ} {X X' : Scheme.{0}} (g : X' ⟶ X) (fX : X ⟶ Spec (.of (ZMod p))) (k : X ⟶ X')
  {FX : X ⟶ X} {FX' : X' ⟶ X'} (hFX : IsFrobPow p N fX FX) (hFX' : IsFrobPow p N (g ≫ fX) FX')
  (hk : k ≫ g = FX) (hk' : g ≫ k = FX')
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

end Sandwich

/-- At every geometric point, the map of strict henselizations along `g` is a universal homeomorphism. -/
def PsiUnivHomeoHyp {X X' : Scheme.{u}} (g : X' ⟶ X) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X'),
    IsIntegralHom (psi g s') ∧ UniversallyInjective (psi g s') ∧ Surjective (psi g s')

section Main

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

end Main

end WeilConjectures.TraceFormula.Finiteness


