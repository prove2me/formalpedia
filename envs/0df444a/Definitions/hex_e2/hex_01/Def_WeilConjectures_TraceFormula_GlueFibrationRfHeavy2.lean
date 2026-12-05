-- Prove2me | Definitions.hex_e2.hex_01.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy2
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:31:07.076154+00:00
-- url     : https://prove2.me/theorems/e201033d-0257-54e5-8e62-eaa55f561817
-- title:
--   Compactly supported pushforward vanishes over the boundary
-- statement:
--   For $g$ proper and locally projective over a perfect field, with $V=g$-image of $P'$ open and $Z$ its closed complement, the restriction to $Z$ of `RfShriekΛ (j' ≫ jP) g` $(K)$ is zero (`isZero_pullbackPlus_closed_RfShriekΛ`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_1c.hex_92.Thm_WeilConjectures_CurveTrace_Trace_shriek_stalk_isZero_outside
import Theorems.hex_01.hex_59.Thm_WeilConjectures_TraceFormula_Glue_isZero_pullbackPlus_rightDerived_of_vanishOver
import Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported pushforward vanishes over the boundary -/

noncomputable section
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

theorem isZero_pullbackPlus_closed_RfShriekΛ {k : Type} [Field k] [PerfectField k]
    {U P' X V Y Z : Scheme.{0}} (jP : P' ⟶ X) [IsOpenImmersion jP] (fbar' : P' ⟶ V) (g : X ⟶ Y)
    [IsProper g] (hg : TraceFormula.Additivity.LocallyProjective k g) (jV : V ⟶ Y) [IsOpenImmersion jV]
    (hpb : IsPullback jP fbar' g jV) (j' : U ⟶ P') [IsOpenImmersion j'] (iZ : Z ⟶ Y)
    [IsClosedImmersion iZ] (hcompl : Set.range iZ.base = (Set.range jV.base)ᶜ)
    (K : DerivedCategory.Plus (Sheaves U n)) :
    IsZero ((pullbackPlus n iZ).obj ((RfShriekΛ n (j' ≫ jP) g).obj K)) := by

  refine WeilConjectures.TraceFormula.Glue.isZero_pullbackPlus_rightDerived_of_vanishOver n g hg iZ _ fun i ↦ ?_
  let W := j' ≫ jP
  let G := (DerivedCategory.homologyFunctor (Sheaves U n) i).obj (DerivedCategory.Plus.ι.obj K)
  let eH : (DerivedCategory.homologyFunctor (Sheaves X n) i).obj
      (DerivedCategory.Plus.ι.obj ((nativeDerivedShriekPlus W n).obj K)) ≅ (nativeShriek W n).obj G :=
    (DerivedCategory.homologyFunctor _ i).mapIso
        ((exactDerivedPlusFactors (nativeShriek W n)).app K) ≪≫
      mapDerivedCategoryHomologyIso (nativeShriek W n) _ i
  refine VanishOver.of_iso ((forgetFunctor X n).mapIso eH ≪≫ (nativeShriekForgetIso W n).app G).symm
    ⟨⟨n, Nat.pos_of_ne_zero (NeZero.ne n), ?_⟩, fun Ω _ _ x hx ↦ ?_⟩
  · change n • 𝟙 ((shriek W).obj ((forgetFunctor U n).obj G)) = 0
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, Coefficients.forget_killed U n G,
      Functor.map_zero]
  · apply WeilConjectures.CurveTrace.Trace.shriek_stalk_isZero_outside (i := W) x
    intro v hv
    have h1 : g (x default) ∈ Set.range jV.base := by
      rw [← hv]
      exact ⟨fbar' (j' v), by simp only [← Scheme.Hom.comp_apply, W, Category.assoc, hpb.w]⟩
    have h2 : g (x default) ∈ (Set.range jV.base)ᶜ := by
      rw [← hcompl]
      exact hx
    exact h2 h1

end WeilConjectures.TraceFormula.Glue


