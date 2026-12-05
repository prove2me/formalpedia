-- Prove2me | solution 1 for WeilConjectures.Etale.ShStalk.stalk_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:07.009252+00:00
-- url     : https://prove2.me/submissions/45116da2-c966-4849-bd99-1d41c506a73d

import Mathlib
import Definitions.hex_c3.hex_f6.Def_WeilConjectures_Etale_StalkBaseChangeThmHeavy
import Theorems.hex_60.hex_4a.Thm_WeilConjectures_Etale_ProLim_mu_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ShStalk.stalk_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

open ProLim

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

/-- The stalk of the base change morphism is the restriction to strict henselization fibres -/
theorem _root_.solution (q : ℕ) (G : SmallEtaleAbelianSheaf Y)
    (z : ToType ((Scheme.pointSmallEtale (s' ≫ g)).sheafFiber.obj
      ((higherDirectImage f q).obj G))) :
    WeilConjectures.Etale.ShStalk.stalkEquiv s' f' q ((smallEtalePullback g').obj G)
        ((Scheme.pointSmallEtale s').sheafFiber.map (higherDirectImageBaseChange h q G)
          ((sheafFiberPullbackIso g s').hom.app ((higherDirectImage f q).obj G) z)) =
      PhiBC h s' q G (WeilConjectures.Etale.ShStalk.stalkEquiv (s' ≫ g) f q G z) := by
  obtain ⟨j, x, hx⟩ := ProLim.mu_surjective (hcY (s' ≫ g) f) (psh (s' ≫ g) f) (hpY (s' ≫ g) f) q
    G (WeilConjectures.Etale.ShStalk.stalkEquiv (s' ≫ g) f q G z)
  have hz := (WeilConjectures.Etale.ShStalk.stalkEquiv (s' ≫ g) f q G).injective ((stalkEquiv_germ (s' ≫ g) f q G j x).trans hx)
  rw [← hz]
  exact (stalk_baseChange_germ h s' q G j x).trans
    (congrArg (PhiBC h s' q G) (stalkEquiv_germ (s' ≫ g) f q G j x).symm)

end WeilConjectures.Etale.ShStalk
end

end
