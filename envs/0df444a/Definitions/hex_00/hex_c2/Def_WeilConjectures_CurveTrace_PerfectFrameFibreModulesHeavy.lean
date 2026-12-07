-- Prove2me | Definitions.hex_00.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModulesHeavy
-- name    : WeilConjectures_CurveTrace_PerfectFrameFibreModulesHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:11:26.103259+00:00
-- url     : https://prove2.me/theorems/00c2d59c-5e27-5967-a305-78d5e77ba6ce
-- title:
--   Stalks of the regular sheaf are coinduced, hence injective
-- statement:
--   `coordinates`, `evaluateOne`, `coinductionMap`, `coinductionIso`: the stalk module is isomorphic to the coinduced module $\operatorname{Hom}_{\mathbb Z/n}(\mathbb Z/n[\operatorname{Aut}M],\mathbb Z/n)$, so it is injective (`injective_fibre`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a5.hex_b8.Def_WeilConjectures_CurveTrace_PerfectFrameFibreCoordinatesHeavy
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules

attribute [local instance] WeilConjectures.CurveTrace.FrameFibreModule.perfectFrameFibreModulesAdditive

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of the regular sheaf are coinduced, hence injective -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.CurveTrace.FrameFibreModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {L : SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X) (n : ℕ)

variable (t : FibPt R.P.hom s)

/-- The stalk module as functions on the automorphism group. -/
def coordinates : moduleObject R s n ≃+ (FrameCover.Group M → ULift.{1} (ZMod n)) := by
  let := TorsionActions.coefficientModule n (fibre R s n) (killed R s n)
  exact (TorsionActions.representation n (fibre R s n) (killed R s n) (action R s n)).asModuleEquiv.toAddEquiv.trans
    (FrameFibre.coordinates R s t (zmodAb.{0} n))

theorem coordinates_single (g h : FrameCover.Group M) (a : moduleObject R s n) :
    coordinates R s n t ((MonoidAlgebra.single g 1 : algebra R n) • a) h =
      coordinates R s n t a (h * g) := by
  let := TorsionActions.coefficientModule n (fibre R s n) (killed R s n)
  change FrameFibre.coordinates R s t (zmodAb.{0} n)
    ((TorsionActions.representation n (fibre R s n) (killed R s n) (action R s n)).asAlgebraHom
      (MonoidAlgebra.single g 1) a) h = _
  rw [Representation.asAlgebraHom_single]
  simp only [one_smul]
  exact FrameFibre.coordinates_action R s t (zmodAb.{0} n) g h a

/-- Evaluation at the identity, as a `ZMod n`-linear map. -/
def evaluateOne : (ModuleCat.restrictScalars (algebraMap (ZMod n) (algebra R n))).obj
    (moduleObject R s n) ⟶ baseModule n := by
  letI : Module (ZMod n) (moduleObject R s n) :=
    inferInstanceAs (Module (ZMod n)
      ((ModuleCat.restrictScalars (algebraMap (ZMod n) (algebra R n))).obj (moduleObject R s n)))
  let u : (ModuleCat.restrictScalars (algebraMap (ZMod n) (algebra R n))).obj
      (moduleObject R s n) →+ ULift.{1} (ZMod n) :=
    { toFun a := coordinates R s n t a 1
      map_zero' := by simp
      map_add' a b := by simp }
  exact ModuleCat.ofHom (u.toZModLinearMap n)

/-- The map from the stalk module to the coinduced module. -/
def coinductionMap : moduleObject R s n ⟶
    CoinducedValues.coinduced n (FrameCover.Group M) (baseModule n) :=
  ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction
    (algebraMap (ZMod n) (algebra R n)) (evaluateOne R s n t)

theorem coinductionMap_values (a : moduleObject R s n) (g : FrameCover.Group M) :
    CoinducedValues.values n (FrameCover.Group M) (baseModule n)
      (coinductionMap R s n t a) g = coordinates R s n t a g := by
  change coordinates R s n t ((MonoidAlgebra.single g 1 : algebra R n) • a) 1 = _
  simpa only [one_mul] using coordinates_single R s n t g 1 a

theorem coinductionMap_bijective : Function.Bijective (coinductionMap R s n t) := by
  constructor
  · intro a b hab
    apply (coordinates R s n t).injective
    funext g
    exact (coinductionMap_values R s n t a g).symm.trans
      ((congrArg (fun f => CoinducedValues.values n (FrameCover.Group M) (baseModule n) f g) hab).trans
        (coinductionMap_values R s n t b g))
  · intro f
    let a := (coordinates R s n t).symm
      (CoinducedValues.equiv n (FrameCover.Group M) (baseModule n) f)
    refine ⟨a, (CoinducedValues.equiv n (FrameCover.Group M) (baseModule n)).injective ?_⟩
    funext g
    change CoinducedValues.values n (FrameCover.Group M) (baseModule n)
      (coinductionMap R s n t a) g = CoinducedValues.values n (FrameCover.Group M) (baseModule n) f g
    rw [coinductionMap_values]
    exact congrFun ((coordinates R s n t).apply_symm_apply _) g

/-- The stalk module is the coinduced module. -/
def coinductionIso : moduleObject R s n ≅
    CoinducedValues.coinduced n (FrameCover.Group M) (baseModule n) := by
  have : IsIso (coinductionMap R s n t) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (coinductionMap_bijective R s n t)
  exact asIso (coinductionMap R s n t)

variable [NeZero n]

include t in
theorem injective_of_lift : Injective (moduleObject R s n) := by
  let : Module.Injective (ZMod n) (ULift.{1} (ZMod n)) :=
    Module.ulift_injective_of_injective (ZMod n) (FiniteCoefficients.zmod_injective n)
  let : Injective (baseModule n) := Module.injective_object_of_injective_module _ _
  have hi : Injective (CoinducedValues.coinduced n (FrameCover.Group M) (baseModule n)) :=
    Injective.injective_of_adjoint
      (ModuleCat.restrictCoextendScalarsAdj (algebraMap (ZMod n) (algebra R n))) (baseModule n)
  exact Injective.of_iso (coinductionIso R s n t).symm hi

theorem injective_fibre : Injective (moduleObject R s n) := by
  have : AlgebraicGeometry.Etale R.P.hom := R.etale
  obtain ⟨y, hy⟩ := R.surjective.surj (s (default : Spec (.of Ω)))
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed R.P.hom s y hy
  exact injective_of_lift R s n ⟨l, hl⟩

end WeilConjectures.CurveTrace.FrameFibreModule


