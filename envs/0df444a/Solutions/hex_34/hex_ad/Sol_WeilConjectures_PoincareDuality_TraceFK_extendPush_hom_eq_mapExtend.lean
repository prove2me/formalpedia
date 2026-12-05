-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.extendPush_hom_eq_mapExtend
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:19:00.684017+00:00
-- url     : https://prove2.me/submissions/2efd7d23-8429-491a-8b95-51efebddd112

import Mathlib
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_be.hex_66.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExtendPushNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.extendPush_hom_eq_mapExtend`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex
open WeilConjectures.TraceFormula.Proj (extendMapG extendMapG_f)
open WeilConjectures.CurveTrace (mapExtendIso mapExtendComponent)
namespace WeilConjectures.PoincareDuality.TraceFK

/-- Two descriptions of the extended image agree -/
theorem _root_.solution
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (T : A ⥤ B) [T.Additive] (K : CochainComplex A ℕ) :
    ((extendPushNatIso T).app K).hom = (mapExtendIso T K).hom := by
  change extendMapG T ComplexShape.embeddingUpNat
      (𝟙 ((T.mapHomologicalComplex (.up ℕ)).obj K)) = _
  ext i : 1
  cases i with
  | ofNat k =>
    erw [extendMapG_f T ComplexShape.embeddingUpNat _ (i := k) (i' := (k : ℤ)) rfl]
    simp only [HomologicalComplex.id_f, Category.id_comp, mapExtendIso,
      HomologicalComplex.Hom.isoOfComponents_hom_f, mapExtendComponent,
      Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    erw [Category.id_comp]
  | negSucc k =>
    exact (T.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat (.negSucc k)
      (by intro j; simp))).eq_of_src _ _

end WeilConjectures.PoincareDuality.TraceFK
end

end
