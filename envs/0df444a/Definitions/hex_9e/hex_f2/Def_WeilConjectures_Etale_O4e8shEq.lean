-- Prove2me | Definitions.hex_9e.hex_f2.Def_WeilConjectures_Etale_O4e8shEq
-- name    : WeilConjectures_Etale_O4e8shEq
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T13:09:22.909597+00:00
-- url     : https://prove2.me/theorems/9ef2f3fe-5285-5ee2-a197-5efa0587bad1
-- title:
--   Transport of extensions by zero along equal maps, and a reading map in degree $2d$
-- statement:
--   * For étale $j=j'$, `o4e8shEq h` is the isomorphism $j_!\cong j'_!$ (identity after substitution).\n* For an open $\iota':W'\to X$, $d$ and $\nu$, `o4e8ψ` is $H^{2d}(X,1_!(\iota'1)_!\Lambda_\nu)\to H^{2d}(X,(1\iota')_!\Lambda_\nu)$ induced by $1_!\cong\mathrm{id}$ and $\iota'\circ1=1\circ\iota'$.
-- source:
--   Transport along an equality of maps; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_af.hex_9a.Def_WeilConjectures_PoincareDuality_ProperTopTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of extensions by zero along equal maps, and a reading map in degree $2d$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim

open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- The isomorphism `j_! ≅ j'_!` for equal étale maps. -/
noncomputable def o4e8shEq {U X : Scheme.{0}} {j j' : U ⟶ X} [Etale j] [Etale j'] (h : j = j') :
    shriek j ≅ shriek j' := by
  subst h
  exact Iso.refl _

/-- The map `H^{2d}(X, 𝟙_! (ι' ≫ 𝟙)_! Λ_ν) ⟶ H^{2d}(X, (𝟙 ≫ ι')_! Λ_ν)` induced by `𝟙_! ≅ 𝟭` and the equality of maps. -/
noncomputable def o4e8ψ (ℓ : ℕ) [Fact ℓ.Prime] {X W' : Scheme.{0}} (ι' : W' ⟶ X) [IsOpenImmersion ι']
    (d ν : ℕ) :
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj
        ((shriek (𝟙 X)).obj ((shriek (ι' ≫ 𝟙 X)).obj (const W' (Lam.{0} ℓ ν)))) ⟶
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj
        ((shriek (𝟙 W' ≫ ι')).obj (const W' (Lam.{0} ℓ ν))) :=
  (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
    ((shriekIdIso X).hom.app _ ≫
      (o4e8shEq (show ι' ≫ 𝟙 X = 𝟙 W' ≫ ι' by rw [Category.comp_id, Category.id_comp])).hom.app _)

end WeilConjectures.Etale


