-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_properCurve_sepClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:06:38.502431+00:00
-- url     : https://prove2.me/submissions/d227ea67-5c65-4145-a5bf-158bdb015115

import Mathlib
import Definitions.hex_91.hex_1e.Def_WeilConjectures_TraceFormula_FinitenessCdCurveSepClosed
import Definitions.hex_19.hex_41.Def_WeilConjectures_HigherDirectImage_CurveRadIntClosureHeavy
import Definitions.hex_81.hex_cf.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsionHeavy
import Theorems.hex_a8.hex_89.Thm_WeilConjectures_TraceFormula_Finiteness_exists_comp_genericMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_properCurve_sepClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Res

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {κ : Type} [Field κ] [IsSepClosed κ] {X : Scheme.{0}} [IsIntegral X]
  (cκ : X ⟶ Spec (CommRingCat.of κ)) [IsProper cκ] [SmoothOfRelativeDimension 1 cκ]
  [GeometricallyIntegral cκ]

set_option maxHeartbeats 1600000 in
include cκ in

/-- Cohomological dimension of a proper curve over a separably closed field -/
theorem _root_.solution (n : ℕ) (hn : (n : κ) ≠ 0)
    (F : SmallEtaleAbelianSheaf X)
    (hF : IsFiniteLocallyConstant ((smallEtalePullback (genericMap X)).obj F))
    (hnF : n • 𝟙 F = 0) (q : ℕ) : Subsingleton (F.H (q + 3)) := by
  let gb := pullback.fst cκ (specBar κ)
  let cb := pullback.snd cκ (specBar κ)
  have : IsProper cb := MorphismProperty.pullback_snd _ _ inferInstance
  have : SmoothOfRelativeDimension 1 cb :=
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
    MorphismProperty.pullback_snd _ _ inferInstance
  have : GeometricallyIntegral cb :=
    MorphismProperty.pullback_snd (P := @GeometricallyIntegral) _ _ inferInstance
  have : AlgebraicGeometry.IsIntegral (pullback cκ (specBar κ)) := GeometricallyIntegral.isIntegral_of_subsingleton cb
  have hn' : (n : AlgebraicClosure κ) ≠ 0 := by
    rw [← map_natCast (algebraMap κ (AlgebraicClosure κ))]
    exact (map_ne_zero _).mpr hn
  let G := (smallEtalePullback gb).obj F
  have hnG : n • 𝟙 G = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hnF, Functor.map_zero]
  obtain ⟨ξ, hξ⟩ := exists_comp_genericMap (X := X) (genericMap (pullback cκ (specBar κ) : Scheme.{0}) ≫ gb) (by
    rw [Scheme.Hom.comp_apply, ← fst_genericPoint cκ]
    congr 1
    rw [← Scheme.fromSpecStalk_closedPoint (x := genericPoint (pullback cκ (specBar κ) : Scheme.{0}))]
    congr 1
    exact Subsingleton.elim _ _)
  have hG : IsFiniteLocallyConstant ((smallEtalePullback (genericMap _)).obj G) := by
    have h1 := isFiniteLocallyConstant_pullback ξ hF
    have e : (smallEtalePullback (genericMap (pullback cκ (specBar κ) : Scheme.{0}))).obj G ≅
        (smallEtalePullback ξ).obj ((smallEtalePullback (genericMap X)).obj F) :=
      ((smallEtalePullbackComp (genericMap (pullback cκ (specBar κ) : Scheme.{0})) gb).app F).symm ≪≫
        eqToIso (by rw [← hξ]) ≪≫ (smallEtalePullbackComp ξ (genericMap X)).app F
    exact (isFiniteLocallyConstant_iso e).mpr h1
  have hXb : Subsingleton (G.H (q + 3)) := subsingleton_H_of_properCurve cb n hn' G hG hnG q
  have h2 := subsingleton_ext_top_of_H G (q + 3)
  have h3 : Subsingleton (Ext (freeSheaf (Scheme.smallEtaleTopology X) (topEtale X)) F (q + 3)) :=
    ⟨fun a b ↦ (bijective_res_algebraicClosure cκ F (q + 3)).1 (h2.elim _ _)⟩
  exact subsingleton_H_of_ext (Scheme.smallEtaleTopology X) (termIsTerminal X) F (q + 3) h3

end WeilConjectures.TraceFormula.Finiteness
end

end
