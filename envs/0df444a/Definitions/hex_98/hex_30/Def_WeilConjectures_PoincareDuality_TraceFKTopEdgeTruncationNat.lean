-- Prove2me | Definitions.hex_98.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncationNat
-- name    : WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncationNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:51.808812+00:00
-- url     : https://prove2.me/theorems/98302782-7135-51fe-82ba-4eb515ac0b37
-- title:
--   The top truncation of a bounded-above diagram
-- statement:
--   `topTruncationNatIso E e`: for a diagram of complexes concentrated in degrees $\le e$, $\tau_{\ge e}E\cong H^e(E)[-e]$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The top truncation of a bounded-above diagram -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

set_option backward.isDefEq.respectTransparency.types false in

/-- `τ_{≥ e} E ≅ H^e(E)[-e]` for a diagram of complexes bounded above by `e`. -/
def topTruncationNatIso {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus A)
    (e : ℤ) [∀ i, (E.obj i).IsLE e] :
    E ⋙ DerivedCategory.Plus.TStructure.t.truncGE e ≅
      E ⋙ DerivedCategory.Plus.homologyFunctor A e ⋙ DerivedCategory.Plus.singleFunctor A e := by
  let T := DerivedCategory.Plus.TStructure.t (C := A)
  let L := E ⋙ T.truncGE e
  let H := DerivedCategory.Plus.homologyFunctor A e
  let S := DerivedCategory.Plus.singleFunctor A e
  let η : E ⋙ H ⟶ L ⋙ H := Functor.whiskerRight
    ((Functor.rightUnitor E).inv ≫ Functor.whiskerLeft E (T.truncGEπ e)) H
  have (i : D) : IsIso (η.app i) := by
    let K := E.obj i
    let B := (T.truncLE (e - 1)).obj K
    have hB : B.IsLE (e - 1) := inferInstanceAs (((T.truncLE (e - 1)).obj K).IsLE (e - 1))
    have eq : η.app i = H.map ((T.truncGEπ e).app K) := by
      simp only [η, NatTrans.comp_app, Functor.whiskerRight_app, Functor.rightUnitor_inv_app,
        Functor.whiskerLeft_app, Category.id_comp, K]
    rw [eq]
    exact isIso_topEdge_truncation (𝟭 (DerivedCategory.Plus A)) K e e
      (DerivedCategory.Plus.isZero_homology_of_isLE B (e - 1) e (by omega))
      (DerivedCategory.Plus.isZero_homology_of_isLE B (e - 1) (e + 1) (by omega))
  letI : IsIso η := NatIso.isIso_of_isIso_app η
  letI (i : D) : (L.obj i).IsLE e := inferInstanceAs (((T.truncGE e).obj (E.obj i)).IsLE e)
  letI (i : D) : (L.obj i).IsGE e := inferInstanceAs (((T.truncGE e).obj (E.obj i)).IsGE e)
  exact concentratedDiagramIso L e ≪≫ (Functor.associator L H S).symm ≪≫
    Functor.isoWhiskerRight (asIso η).symm S ≪≫ Functor.associator E H S

end WeilConjectures.PoincareDuality.TraceFK


