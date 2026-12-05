-- Prove2me | Definitions.hex_55.hex_db.Def_WeilConjectures_HigherDirectImage_CurveAlg
-- name    : WeilConjectures_HigherDirectImage_CurveAlg
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:17:26.497374+00:00
-- url     : https://prove2.me/theorems/55dba9ee-81d9-517c-ae56-4d44d62ffffd
-- title:
--   The residue field of $O^{sh}_{\bar t}$ over $A$
-- statement:
--   For a specialization $\alpha:\bar t\to\bar s$ of geometric points of $\operatorname{Spec}A$, the file introduces `phiKap t`: $A\to\kappa_{\bar t}$ and proves that `rhoT` restricts to the canonical map on $A$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3b.hex_ee.Def_WeilConjectures_HigherDirectImage_CurveR2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The residue field of $O^{sh}_{\bar t}$ over $A$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A]
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}

variable (t) in

/-- The map `A → κ_t`. -/
abbrev phiKap : A →+* kap t := (algebraMap (OSh t) (kap t)).comp (algebraMap A (OSh t))

variable (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

lemma rhoT_comp_algebraMap :
    (rhoT α).hom.comp (algebraMap A (OSh s)) =
      (algebraMap (kap t) (AlgebraicClosure (kap t))).comp (phiKap t) := by
  have e : CommRingCat.ofHom (algebraMap A (OSh s)) ≫ rhoT α =
      CommRingCat.ofHom ((algebraMap (kap t) (AlgebraicClosure (kap t))).comp (phiKap t)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← ptT_eq, P1BaseChange.specMap_algebraMap_OSh]
    change specBar (kap t) ≫ Spec.map (CommRingCat.ofHom (algebraMap (OSh t) (kap t))) ≫
      Sp.cα α ≫ ShStalk.tc s = _
    rw [Sp.cα_tc, ← P1BaseChange.specMap_algebraMap_OSh, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  exact congrArg CommRingCat.Hom.hom e

end WeilConjectures.HigherDirectImage.Curve


