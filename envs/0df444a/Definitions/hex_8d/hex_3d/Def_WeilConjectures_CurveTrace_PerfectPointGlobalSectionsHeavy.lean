-- Prove2me | Definitions.hex_8d.hex_3d.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSectionsHeavy
-- name    : WeilConjectures_CurveTrace_PerfectPointGlobalSectionsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:23.723167+00:00
-- url     : https://prove2.me/theorems/8d3d01cf-ca67-587d-a689-33f4f31ba004
-- title:
--   Global sections on a finite scheme over an algebraically closed field
-- statement:
--   `finitePointGlobalSectionsEquiv`: for $Z$ finite over an algebraically closed $K$, $\Gamma(Z,T)\cong\prod_tT_t$ over the $K$-points $t$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_f9.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy2
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections on a finite scheme over an algebraically closed field -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : Y ⟶ X) (F : SmallEtaleAbelianSheaf Y)

variable {F} {H : SmallEtaleAbelianSheaf Y} (a : F ⟶ H)

variable (K : Type) [Field K] [IsSepClosed K]
  (G : SmallEtaleAbelianSheaf (Spec (.of K)))

variable {G} {H' : SmallEtaleAbelianSheaf (Spec (.of K))} (b : G ⟶ H')

variable [IsAlgClosed K] {Z : Scheme.{0}} (g : Z ⟶ Spec (.of K)) [IsFinite g]
  (T : SmallEtaleAbelianSheaf Z)
/-- Global sections on a finite scheme as the product of the stalks at its points. -/
def finitePointGlobalSectionsEquiv : ToType ((CompactSupportModel.sectionsFunctor (X := Z)).obj T) ≃+
    ((t : FibPt g (𝟙 (Spec (.of K)))) → ToType ((Scheme.pointSmallEtale t.val).sheafFiber.obj T)) :=
  (pushforwardGlobalSectionsIso g T).addCommGroupIsoToAddEquiv.trans
    ((sepClosedGlobalFibreIso K ((smallEtalePushforward g).obj T)).addCommGroupIsoToAddEquiv.trans
      (WeilConjectures.Etale.stalkEquiv (f := g) (s := 𝟙 (Spec (.of K))) T))

end WeilConjectures.CurveTrace


