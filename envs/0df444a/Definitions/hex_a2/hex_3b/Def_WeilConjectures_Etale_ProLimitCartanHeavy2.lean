-- Prove2me | Definitions.hex_a2.hex_3b.Def_WeilConjectures_Etale_ProLimitCartanHeavy2
-- name    : WeilConjectures_Etale_ProLimitCartanHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:11:42.634611+00:00
-- url     : https://prove2.me/theorems/a23b1b93-10e4-5c9b-8b49-1bbe0b87ed82
-- title:
--   The sheafified left Kan extension of an injective sheaf is acyclic on descended objects
-- statement:
--   For an injective abelian sheaf $G$ on $Y_{ét}$ and a descended object $U$, $\operatorname{Ext}^{q+1}(\mathbb Z[U],(p^{-1}_{\mathrm{pre}}G)^{\#})=0$, where $p^{-1}_{\mathrm{pre}}G$ is the left Kan extension along base change (`ext_pullback_injective`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 10.9 (tag 03F9): vanishing of higher Čech cohomology on a cofinal system of coverings implies vanishing of cohomology, p. 16. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8f.hex_88.Def_WeilConjectures_Etale_CechInjectiveAcyclicHeavy
import Definitions.hex_41.hex_38.Def_WeilConjectures_Etale_ProLimitCartanHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The sheafified left Kan extension of an injective sheaf is acyclic on descended objects -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)

section Rebase

variable {i m : I} (b : m ⟶ i) (V : (E.obj i).left.Etale)

variable {k : I} {a : k ⟶ i} {V' : (E.obj k).left.Etale} (d : DescHom a V' V) (b' : m ⟶ k)
  (h : b' ≫ a = b)

end Rebase

section CartanSec

open Cech

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

include hc hp in

theorem ext_pullback_injective (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) [Injective G]
    {U : c.pt.Etale} (hU : U ∈ descB c) (q : ℕ) :
    Subsingleton (Abelian.Ext (freeSheaf (Scheme.smallEtaleTopology c.pt) U)
      ((presheafToSheaf (Scheme.smallEtaleTopology c.pt) Ab.{u + 1}).obj (lanP p G)) (q + 1)) :=
  cartan (cartanData hc p hp) (fun _ _ _ h ↦ h.2.2 G inferInstance) hU q

end CartanSec

end WeilConjectures.Etale.ProLim


