-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.pushPull_unit_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:42:41.293009+00:00
-- url     : https://prove2.me/submissions/1d0873f7-0976-4683-a64e-8c77a581c8a9

import Mathlib
import Definitions.hex_2a.hex_23.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforward
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement
import Definitions.hex_86.hex_73.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.pushPull_unit_isIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Push

variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable [IsFinite g]

/-- Pullback along an automorphism of a pushed acyclic resolution computes derived sections -/
theorem _root_.solution (σ : Y ⟶ Y) [IsIso σ] (K' : CochainComplex.Plus (Sheaves Y' n)) (a : ℤ)
    [K'.obj.IsStrictlyGE a]
    (hK : ∀ q, IsExtAcyclic (Godement.integralSheaf Y') ((forgetFunctor Y' n).obj (K'.obj.X q))) :
    IsIso ((nativeSections Y n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj ((coefficientPullback n σ).mapCochainComplexPlus.obj
        ((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj K')))) := by
  letI : ((coefficientPullback n σ).mapCochainComplexPlus.obj
      ((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj K')).obj.IsStrictlyGE a := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro q hq
    exact (coefficientPullback n σ).map_isZero ((CoefficientFibre.coefficientPushforward n g).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE K'.obj a q hq))
  refine nativeSections_unit_isIso_of_underlying_acyclic Y n _ a fun q => ?_
  exact isExtAcyclic_of_iso ((coefficientPullbackForgetIso n σ).app _).symm
    (Godement.pullback_extAcyclic σ (isExtAcyclic_of_iso
      ((CoefficientFibre.coefficientPushforwardForgetIso n g).app _).symm
      (ParallelComponents.Comparison.finitePush_extAcyclic g _ (hK q))))

end Push

section BaseChange

variable (n : ℕ)
  {Y Y' : Scheme.{0}}
  (g : Y' ⟶ Y)
  [IsFinite g]
  (σ : Y ⟶ Y)
  [IsIso σ]
  (σ' : Y' ⟶ Y')
  [IsIso σ']

end BaseChange

section ClosedR1Ab

variable {Xb Ub Zb Zh : Scheme.{0}}
  (ι : Ub ⟶ Xb)
  [IsOpenImmersion ι]
  (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib]
  (ip : Zh ⟶ Ub)
  [IsClosedImmersion ip]
  (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ]

variable (σ : Xb ⟶ Xb)
  (σZ : Zb ⟶ Zb)

variable {Z U : Scheme.{0}}
  (iZ : Z ⟶ U)

end ClosedR1Ab

section ClosedR1Lambda

variable (n : ℕ)

variable {Xb Ub Zb Zh Z U : Scheme.{0}}
  (ι : Ub ⟶ Xb)
  [IsOpenImmersion ι]
  (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib]
  (ip : Zh ⟶ Ub)
  [IsClosedImmersion ip]
  (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ]
  (iZ : Z ⟶ U)

variable (σ : Xb ⟶ Xb)
  [IsIso σ]
  (σZ : Zb ⟶ Zb)
  [IsIso σZ]

end ClosedR1Lambda

section Closed

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U Z : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (iZ : Z ⟶ U) [IsClosedImmersion iZ]

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

end Closed

end WeilConjectures.CurveTrace.Trace
end

end
