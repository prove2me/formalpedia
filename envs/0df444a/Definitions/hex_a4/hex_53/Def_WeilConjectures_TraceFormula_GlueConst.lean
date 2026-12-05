-- Prove2me | Definitions.hex_a4.hex_53.Def_WeilConjectures_TraceFormula_GlueConst
-- name    : WeilConjectures_TraceFormula_GlueConst
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:43:21.638131+00:00
-- url     : https://prove2.me/theorems/a4536b27-dbed-519e-a066-954940805957
-- title:
--   The constant coefficient sheaf on the compact geometric model
-- statement:
--   Here `Sheaves Y n` is the category of étale sheaves of $\mathbb Z/n$-modules on $Y$. For $f:X\to\operatorname{Spec}\mathbb F_p$: `levelSheaf n f` is the extension by zero to the geometric compactification of the pulled-back constant sheaf $\mathbb Z/n$, and `levelBeta` its Frobenius structure; `levelGroup n` $=\mathbb Z/n$ as an abelian group, `levelC0`, `levelPsi`, `levelDescAb` identifications with the constant sheaf, and `levelLamIso` $:\mathbb Z/\ell^{\nu+1}\cong\Lambda_\nu$. The inclusion for the identity compactification is an isomorphism (instance).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a1.hex_3d.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveCoefficient
import Definitions.hex_5a.hex_2a.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveSectionsSquare
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
import Definitions.hex_ba.hex_31.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjMain
import Definitions.hex_9e.hex_f1.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeom
import Definitions.hex_a2.hex_0e.Def_WeilConjectures_TraceFormula_CorollaryRqMain
import Definitions.hex_00.hex_e6.Def_WeilConjectures_TraceFormula_NoetherFixedFrob

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The constant coefficient sheaf on the compact geometric model -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal
open WeilConjectures.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section LevelSheaf

variable (n : ℕ) {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k))

/-- The extension by zero of the constant sheaf `ℤ/n` to the geometric compactification. -/
def levelSheaf : Sheaves (geom f) n :=
  (nativeShriek (compactGeometricInclusion f (𝟙 X)) n).obj
    ((coefficientPullback n (compactGeometricProjection f (𝟙 X))).obj (constSheaf n X))

/-- The Frobenius structure on `levelSheaf n f`. -/
def levelBeta :
    (coefficientPullback n (Noether.frobAut p f).hom).obj (levelSheaf n f) ⟶ levelSheaf n f :=
  (nativeShriekPullbackIso n (compactGeometricInclusion f (𝟙 X)) (Noether.frobAut p f).hom
      (compactGeometricFrobenius p f (𝟙 X)).hom (compactGeometricInclusion f (𝟙 X))
      (compactGeometricFrobenius_cartesian p f (𝟙 X))).hom.app
      ((coefficientPullback n (compactGeometricProjection f (𝟙 X))).obj (constSheaf n X)) ≫
    (nativeShriek (compactGeometricInclusion f (𝟙 X)) n).map
      ((coefficientDescentIso n (compactGeometricProjection f (𝟙 X))
        (compactGeometricFrobenius p f (𝟙 X)).hom
        (compactGeometricFrobenius_projection p f (𝟙 X))).hom.app (constSheaf n X))

end LevelSheaf

section Core


section CoreGen

variable {U X V Y : Scheme.{0}} (φ : U ≅ X) (f : Y ⟶ X) (p : V ⟶ U) (φ' : V ≅ Y)
  (H : IsPullback p φ'.hom φ.hom f) (hc : f ≫ φ.inv = φ'.inv ≫ p)

end CoreGen

end Core

section Reduction

variable (n : ℕ) {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k))

/-- For the identity compactification, the geometric inclusion is an isomorphism. Registered as an instance. -/
instance compactGeometricInclusion_isIso_one : IsIso (compactGeometricInclusion f (𝟙 X)) := by
  dsimp only [compactGeometricInclusion]
  infer_instance

/-- The group `ℤ/n` as an object of `Ab`. -/
abbrev levelGroup : Ab.{1} := AddCommGrpCat.of (ModuleCat.of (ZMod n) (ULift.{1} (ZMod n)))

/-- The constant sheaf `ℤ/n`, forgotten to abelian groups, as the constant sheaf `levelGroup n`. -/
def levelC0 : (forgetFunctor X n).obj (constSheaf n X) ≅ const X (levelGroup n) :=
  (inverseForgetIso n).app ⟨const X (levelGroup n),
    constantModuleKilled n (ModuleCat.of (ZMod n) (ULift.{1} (ZMod n))) X⟩

/-- The pulled-back constant sheaf, forgotten to abelian groups, as a constant sheaf. -/
def levelPsi :
    (forgetFunctor (compactGeometricOpen f (𝟙 X)) n).obj
        ((coefficientPullback n (compactGeometricProjection f (𝟙 X))).obj (constSheaf n X)) ≅
      const (compactGeometricOpen f (𝟙 X)) (levelGroup n) :=
  (coefficientPullbackForgetIso n (compactGeometricProjection f (𝟙 X))).app (constSheaf n X) ≪≫
    (smallEtalePullback (compactGeometricProjection f (𝟙 X))).mapIso (levelC0 n) ≪≫
    constIso (compactGeometricProjection f (𝟙 X)) (levelGroup n)

/-- The Frobenius descent map on the pulled-back constant sheaf of abelian groups. -/
def levelDescAb :
    (smallEtalePullback (compactGeometricFrobenius p f (𝟙 X)).hom).obj
        ((forgetFunctor (compactGeometricOpen f (𝟙 X)) n).obj
          ((coefficientPullback n (compactGeometricProjection f (𝟙 X))).obj (constSheaf n X))) ⟶
      (forgetFunctor (compactGeometricOpen f (𝟙 X)) n).obj
          ((coefficientPullback n (compactGeometricProjection f (𝟙 X))).obj (constSheaf n X)) :=
  (coefficientPullbackForgetIso n (compactGeometricFrobenius p f (𝟙 X)).hom).inv.app
      ((coefficientPullback n (compactGeometricProjection f (𝟙 X))).obj (constSheaf n X)) ≫
    (forgetFunctor (compactGeometricOpen f (𝟙 X)) n).map
      ((coefficientDescentIso n (compactGeometricProjection f (𝟙 X))
        (compactGeometricFrobenius p f (𝟙 X)).hom
        (compactGeometricFrobenius_projection p f (𝟙 X))).hom.app (constSheaf n X))

end Reduction

section Const

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

/-- `ℤ/ℓ^{ν+1}` as the coefficient ring `Λ_ν`. -/
def levelLamIso : levelGroup (ℓ ^ (ν + 1)) ≅ Lam.{0} ℓ ν := Iso.refl _

end Const

end WeilConjectures.TraceFormula.Glue


