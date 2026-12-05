-- Prove2me | Definitions.hex_63.hex_65.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionSite
-- name    : WeilConjectures_Etale_TraceFlatSupportRestrictionSite
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:24.781042+00:00
-- url     : https://prove2.me/theorems/636556eb-274b-5f34-a759-80d2699678d4
-- title:
--   Counits of étale images along a cartesian square
-- statement:
--   For a cartesian square of étale maps, the counits of the étale image adjunctions of $j$ and $j'$ correspond under base change (`restrCartesianSite_counit`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_19.hex_ab.Def_WeilConjectures_Etale_ShriekFiniteEtaleAux
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_a8.hex_db.Def_WeilConjectures_TraceFormula_FinitenessTrace
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic
import Definitions.hex_3a.hex_c5.Def_WeilConjectures_TraceFormula_FinitenessTraceLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Counits of étale images along a cartesian square -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.CurveTrace.ParallelComponents.Pasting
open WeilConjectures.Etale.ShriekFin (bcMap_left)

namespace WeilConjectures.Etale.TraceFlat

local notation "bc" => smallEtaleBaseChange

variable {U P U' P' : Scheme.{0}} (j : U ⟶ P) [Etale j]
  (i : P' ⟶ P) (u : U' ⟶ U) (j' : U' ⟶ P') [Etale j']
  (h : IsPullback u j' j i)

set_option backward.isDefEq.respectTransparency.types false in

theorem restrCartesianSite_counit (V : P.Etale) :
    (etaleMap j').map ((bcTau h.flip).app V) ≫ (etaleMapAdj j').counit.app ((bc i).obj V) =
      (shriekCartesianSiteIso j i u j' h).hom.app ((bc j).obj V) ≫
        (bc i).map ((etaleMapAdj j).counit.app V) := by
  let W := (bc j).obj V
  let A := (etaleMap j').obj ((bc u).obj W)
  let T := (bc i).obj V
  let E := (bc i).obj ((etaleMap j).obj W)
  let a : A ⟶ T := (etaleMap j').map ((bcTau h.flip).app V) ≫
    (etaleMapAdj j').counit.app T
  let c : A ⟶ E := (shriekCartesianSiteIso j i u j' h).hom.app W
  let b : E ⟶ T := (bc i).map ((etaleMapAdj j).counit.app V)
  let l := pullback.fst V.hom i
  let l' := pullback.fst W.hom u
  let l₀ := pullback.fst V.hom j
  let e := pullback.fst (W.hom ≫ j) i
  have ha : a.left ≫ l = l' ≫ l₀ := by
    change (bcTauLeft h.flip V.hom ≫ pullback.fst (pullback.snd V.hom i) j') ≫ l =
      l' ≫ l₀
    exact (Category.assoc _ _ _).trans (bcTauLeft_fst_fst h.flip V.hom)
  have hb : b.left ≫ l = e ≫ l₀ := by
    change ((bc i).map ((etaleMapAdj j).counit.app V)).left ≫ l =
      e ≫ ((etaleMapAdj j).counit.app V).left
    rw [bcMap_left]
    exact pullback.lift_fst _ _ _
  have hc : c.left ≫ e = l' :=
    ((IsPullback.of_hasPullback W.hom u).paste_vert h).isoPullback_hom_fst
  change a = c ≫ b
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change a.left ≫ l = (c.left ≫ b.left) ≫ l
    exact ha.trans (((Category.assoc c.left b.left l).trans
      ((congrArg (fun k ↦ c.left ≫ k) hb).trans
        ((Category.assoc c.left e l₀).symm.trans
          (congrArg (fun k ↦ k ≫ l₀) hc)))).symm)
  · exact (MorphismProperty.Over.w a).trans (MorphismProperty.Over.w (c ≫ b)).symm

end WeilConjectures.Etale.TraceFlat


