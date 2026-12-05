-- Prove2me | Definitions.hex_8e.hex_1b.Def_WeilConjectures_Etale_TraceFlatNaturality
-- name    : WeilConjectures_Etale_TraceFlatNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:21.106197+00:00
-- url     : https://prove2.me/theorems/8e1b1dd7-e7dc-5797-9d32-455ffeea7905
-- title:
--   Naturality of stalk components
-- statement:
--   For $f:X\to Y$, a geometric point $s$ and a morphism $F\to G$ of abelian sheaves on $Y_{ét}$, the stalk identifications and the trace components at each fibre point are natural in the sheaf (`componentIso_naturality`, `traceComponent_naturality`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_3c.hex_71.Def_WeilConjectures_CurveTrace_PerfectFiniteStalkNaturality
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank
import Definitions.hex_05.hex_4e.Def_WeilConjectures_Etale_TraceFlatGluing
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk
import Definitions.hex_a8.hex_db.Def_WeilConjectures_TraceFormula_FinitenessTrace
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic
import Definitions.hex_3a.hex_c5.Def_WeilConjectures_TraceFormula_FinitenessTraceLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of stalk components -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite


namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

local notation "A" => smallEtalePullback f ⋙ smallEtalePushforward f

section Stalk

variable {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  {F G : SmallEtaleAbelianSheaf Y} (a : F ⟶ G)

theorem componentIso_naturality (t : FibPt f s) :
    (Scheme.pointSmallEtale t.val).sheafFiber.map ((smallEtalePullback f).map a) ≫
      (componentIso f s G t).hom =
    (componentIso f s F t).hom ≫ (Scheme.pointSmallEtale s).sheafFiber.map a := by
  rcases t with ⟨t, ht⟩
  subst s
  exact (sheafFiberPullbackIso f t).inv.naturality a

theorem traceComponent_naturality (t : FibPt f s) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((A).map a) ≫ traceComponent f s G t =
      traceComponent f s F t ≫ (Scheme.pointSmallEtale s).sheafFiber.map a := by
  let pt := Scheme.pointSmallEtale s
  let m := (smallEtalePullback f).map a
  let i := (componentIso f s G t).hom
  let j := (componentIso f s F t).hom
  let r := stalkMap f s ((smallEtalePullback f).obj F) t
  let q := stalkMap f s ((smallEtalePullback f).obj G) t
  change pt.sheafFiber.map ((smallEtalePushforward f).map m) ≫ (q ≫ i) =
    (r ≫ j) ≫ pt.sheafFiber.map a
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun h ↦ h ≫ i) (CurveTrace.finiteStalkMap_naturality f s m t)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun h ↦ r ≫ h) (componentIso_naturality f s a t)).trans
          (Category.assoc _ _ _).symm)))

variable [IsFinite f]

end Stalk

variable [IsFinite f]

end WeilConjectures.Etale.TraceFlat


