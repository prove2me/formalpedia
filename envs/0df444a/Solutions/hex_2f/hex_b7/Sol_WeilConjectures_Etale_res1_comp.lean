-- Prove2me | solution 1 for WeilConjectures.Etale.res1_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:37:19.834169+00:00
-- url     : https://prove2.me/submissions/34bb8555-6935-47c8-8a75-bbf8a662432b

import Mathlib
import Theorems.hex_c0.hex_21.Thm_WeilConjectures_P1Proper_TorsorClass_torsorClassHyp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.res1_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.P1Proper.Torsor0A5G
open WeilConjectures.Etale.CohPb

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

/-- Restriction in $H^1$ is functorial -/
theorem _root_.solution {X Y Z : Scheme.{u}} (g : Y ⟶ X) (h : Z ⟶ Y) (M : Ab.{u + 1}) [Finite M]
    (ξ : H1 X M) : res1 (h ≫ g) M ξ = res1 h M (res1 g M ξ) := by
  obtain ⟨cl, hcl⟩ := WeilConjectures.P1Proper.TorsorClass.torsorClassHyp M
  obtain ⟨P, rfl⟩ := hcl.surj X ξ
  let Q₁ := P.pullback g
  let Q₂ := Q₁.pullback h
  have h₁ : cl Y Q₁ = res1 g M (cl X P) :=
    hcl.pullback X Y g P Q₁ (pullback.fst P.p g) (P.isPullback_pullback g)
      (fun m ↦ P.act_pullback_fst g m)
  have h₂ : cl Z Q₂ = res1 h M (cl Y Q₁) :=
    hcl.pullback Y Z h Q₁ Q₂ (pullback.fst Q₁.p h) (Q₁.isPullback_pullback h)
      (fun m ↦ Q₁.act_pullback_fst h m)
  have h₃ : cl Z Q₂ = res1 (h ≫ g) M (cl X P) :=
    hcl.pullback X Z (h ≫ g) P Q₂ (pullback.fst Q₁.p h ≫ pullback.fst P.p g)
      ((Q₁.isPullback_pullback h).paste_horiz (P.isPullback_pullback g))
      (fun m ↦ by
        rw [← Category.assoc, Q₁.act_pullback_fst h m, Category.assoc, Category.assoc]
        congr 1
        exact P.act_pullback_fst g m)
  rw [← h₃, h₂, h₁]

end WeilConjectures.Etale
end

end
