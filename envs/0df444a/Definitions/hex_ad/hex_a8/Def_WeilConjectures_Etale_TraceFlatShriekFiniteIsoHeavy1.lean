-- Prove2me | Definitions.hex_ad.hex_a8.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy1
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:50:40.270724+00:00
-- url     : https://prove2.me/theorems/ada80e32-78d6-53a0-9443-b35bc5f2807d
-- title:
--   Maps into stalks of a finite pushforward are determined by components
-- statement:
--   Two maps into the stalk of $f_*G$ at a geometric point that agree after every stalk component are equal (private lemma). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_47.hex_46.Thm_WeilConjectures_Etale_stalkHom_injective
import Definitions.hex_d3.hex_cf.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Maps into stalks of a finite pushforward are determined by components -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)
  (G : SmallEtaleAbelianSheaf V)

local notation "h" => finiteShriekSquare a f

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)]

section Stalk

variable {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)

set_option backward.isDefEq.respectTransparency.types false in
private lemma stalkMap_hom_ext (G : SmallEtaleAbelianSheaf C)
    {Z : Ab.{1}} {m n : Z ⟶ (Scheme.pointSmallEtale s).sheafFiber.obj
      ((smallEtalePushforward f).obj G)}
    (h : ∀ t : FibPt f s, m ≫ stalkMap f s G t = n ≫ stalkMap f s G t) : m = n := by
  refine ConcreteCategory.hom_ext _ _ (fun z ↦ ?_)
  apply (WeilConjectures.Etale.stalkHom_injective (f := f) (s := s) G)
  funext t
  change stalkMap f s G t (m z) = stalkMap f s G t (n z)
  simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom (h t) z

end Stalk

end WeilConjectures.Etale.TraceFlat


