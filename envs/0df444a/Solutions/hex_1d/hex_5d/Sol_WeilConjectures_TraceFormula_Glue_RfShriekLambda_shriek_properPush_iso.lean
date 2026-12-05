-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.RfShriekLambda_shriek_properPush_iso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T12:01:14.982657+00:00
-- url     : https://prove2.me/submissions/174409de-3407-4a52-b36f-9e930b1c4381

import Mathlib
import Definitions.hex_c7.hex_6f.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy1
import Definitions.hex_e2.hex_01.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Glue.RfShriekLambda_shriek_properPush_iso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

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

/-- Compactly supported pushforward through a proper compactification -/
theorem _root_.solution {k : Type} [Field k] [PerfectField k]
    {U P' X V Y : Scheme.{0}}
    (jP : P' ⟶ X) [IsOpenImmersion jP] (fbar' : P' ⟶ V) (g : X ⟶ Y) [IsProper g]
    (hg : TraceFormula.Additivity.LocallyProjective k g) (jV : V ⟶ Y)
    [IsOpenImmersion jV] (hpb : IsPullback jP fbar' g jV) (j' : U ⟶ P') [IsOpenImmersion j']
    (K : DerivedCategory.Plus (Sheaves U n)) :
    Nonempty ((nativeDerivedShriekPlus jV n).obj ((RfShriekΛ n j' fbar').obj K) ≅
      (RfShriekΛ n (j' ≫ jP) g).obj K) := by
  let Zc : TopologicalSpace.Closeds Y :=
    ⟨(Set.range jV.base)ᶜ, jV.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Zc
  have hcompl : Set.range I.subschemeι.base = (Set.range jV.base)ᶜ := by
    have h := I.range_subschemeι
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
    exact h
  have hZ := isZero_pullbackPlus_closed_RfShriekΛ n jP fbar' g hg jV hpb j' I.subschemeι hcompl K
  obtain ⟨a⟩ := iso_shriek_of_isZero_closed n I.subschemeι jV hcompl _ hZ
  obtain ⟨b⟩ := pullbackPlus_open_RfShriekΛ_iso n jP fbar' g jV hpb j' K
  exact ⟨(nativeDerivedShriekPlus jV n).mapIso b.symm ≪≫ a⟩

end WeilConjectures.TraceFormula.Glue
end

end
