-- Prove2me | Definitions.hex_bf.hex_55.Def_WeilConjectures_Etale_TraceFlatShriekStalkRestrPullback
-- name    : WeilConjectures_Etale_TraceFlatShriekStalkRestrPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:23.901566+00:00
-- url     : https://prove2.me/theorems/bf55fc6a-6d86-5cb1-844b-eb30121b2073
-- title:
--   Restriction and pullback agree on stalks along an étale map
-- statement:
--   For $j:U\to X$ étale and a geometric point $u$ of $U$: the unit of the étale image adjunction moves the point compatibly, and the unit of restriction followed by restriction along it is the identity (private lemmas).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_19.hex_ab.Def_WeilConjectures_Etale_ShriekFiniteEtaleAux
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_28.hex_8a.Def_WeilConjectures_Etale_TraceFlatShriekStalkGenerator
import Definitions.hex_a8.hex_db.Def_WeilConjectures_TraceFormula_FinitenessTrace
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic
import Definitions.hex_3a.hex_c5.Def_WeilConjectures_TraceFormula_FinitenessTraceLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction and pullback agree on stalks along an étale map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
  {K : Type} [Field K] [IsSepClosed K] (u : Spec (.of K) ⟶ U)

set_option backward.isDefEq.respectTransparency.types false in
private lemma etaleDiagonal_point (W : U.Etale) (x : (Scheme.pointSmallEtale u).fiber.obj W) :
    (Scheme.pointSmallEtale u).fiber.map ((etaleMapAdj j).unit.app W) x =
      fiberCompEquiv j u ((etaleMap j).obj W)
        (etaleImageNeighbourhood j (u ≫ j) ⟨u, rfl⟩ W x) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (x.left ≫ ((etaleMapAdj j).unit.app W).left) ≫
        pullback.fst (W.hom ≫ j) j = _
    erw [Category.assoc, ShriekFin.etaleUnit_left, pullback.lift_fst, Category.comp_id]
    exact (pullback.lift_fst _ _ _).symm
  · change (x.left ≫ ((etaleMapAdj j).unit.app W).left) ≫
        pullback.snd (W.hom ≫ j) j = _
    erw [Category.assoc, ShriekFin.etaleUnit_left, pullback.lift_snd]
    exact (Over.w x).trans (pullback.lift_snd _ _ _).symm

set_option backward.isDefEq.respectTransparency.types false in
private lemma restrUnit_section (F : SmallEtaleAbelianSheaf X) (W : U.Etale) :
    ((restrAdj j).unit.app F).hom.app (op ((etaleMap j).obj W)) ≫
      ((restr j).obj F).obj.map ((etaleMapAdj j).unit.app W).op = 𝟙 _ := by
  let T := etaleMap j
  let A := etaleMapAdj j
  let m := A.unit.app W
  let c := A.counit.app (T.obj W)
  change F.obj.map c.op ≫ F.obj.map (T.map m).op = 𝟙 _
  erw [← Functor.map_comp, ← op_comp, A.left_triangle_components W]
  exact F.obj.map_id _

end WeilConjectures.Etale.TraceFlat


