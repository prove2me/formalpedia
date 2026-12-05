-- Prove2me | solution 1 for WeilConjectures.Etale.derivedPushCompositionNatIso_id_right
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:25:56.26817+00:00
-- url     : https://prove2.me/submissions/aa29a690-8977-4761-9882-c659b40d19ee

import Mathlib
import Definitions.hex_29.hex_5f.Def_WeilConjectures_Homological_DerivedPushCompositionNatIsoIdRightDefs
import Theorems.hex_87.hex_94.Thm_WeilConjectures_CurveTrace_GaloisPush_pushComp_id_right
import Theorems.hex_95.hex_b7.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_hom_eq
import Theorems.hex_16.hex_13.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_naturality_right
import Theorems.hex_82.hex_03.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_eqToIso_pushforward
import Theorems.hex_3b.hex_d4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_trans
import Theorems.hex_2d.hex_f9.Thm_WeilConjectures_Homological_rightDerivedCompositionNatIso_id_right

attribute [local instance] WeilConjectures.Homological.o3bc5gb1IdPresInjA WeilConjectures.Etale.o3bc5gb1PreservesInjective WeilConjectures.Etale.o3bc5gb1IdPreservesInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedPushCompositionNatIso_id_right`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso derivedPushCompositionNatIso)
open WeilConjectures.Homological


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

section Normalisation

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

section Composition

variable [EnoughInjectives A] [EnoughInjectives B]

end Composition

end Normalisation

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open WeilConjectures.Etale.DerivedPushCocycle (derivedPushCompositionNatIso_hom_eq rightDerivedOfNatIso_trans rightDerivedOfNatIso_eqToIso_pushforward rightDerivedCompositionNatIso_naturality_right)
open WeilConjectures.CurveTrace.GaloisPush (pushComp_id_right)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma chain {𝒞 : Type*} [Category* 𝒞] {a b c c' d e f : 𝒞} {s : a ⟶ b} {x : b ⟶ c}
    {y : c ⟶ d} {p : d ⟶ e} {q : e ⟶ f} {z : b ⟶ c'} {w : c' ⟶ d} {r : c' ⟶ f} {t : a ⟶ f}
    (nr : z ≫ w = x ≫ y) (idr : w ≫ p ≫ q = r) (key : s ≫ z ≫ r = t) :
    s ≫ x ≫ y ≫ p ≫ q = t := by
  rw [← key, ← idr, ← reassoc_of% nr]

variable {X Y : Scheme.{0}}

/-- Normalization of the composition of derived pushforwards on the right -/
theorem _root_.solution (f : X ⟶ Y)
    (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (derivedPushCompositionNatIso f (𝟙 Y)).hom.app M ≫
        (pushIdPlus Y).hom.app ((derivedPush f).obj M) =
      (eqToHom (congrArg (fun m ↦ derivedPush m) (Category.comp_id f))).app M := by
  have e : (smallEtalePushforwardComp f (𝟙 Y)).symm ≪≫
      Functor.isoWhiskerLeft (smallEtalePushforward f) (smallEtalePushforwardId Y) ≪≫
      Functor.rightUnitor (smallEtalePushforward f) =
      eqToIso (congrArg smallEtalePushforward (Category.comp_id f)) := by
    refine Iso.ext (NatTrans.ext (funext fun H ↦ ?_))
    simpa using pushComp_id_right f H
  have key := congrArg (fun t ↦ (rightDerivedOfNatIso t).hom.app M) e
  simp only [rightDerivedOfNatIso_trans, Iso.trans_hom, NatTrans.comp_app] at key
  rw [rightDerivedOfNatIso_eqToIso_pushforward (Category.comp_id f)] at key
  have nr := congr_app (rightDerivedCompositionNatIso_naturality_right (smallEtalePushforward f)
    (smallEtalePushforwardId Y)) M
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at nr
  rw [derivedPushCompositionNatIso_hom_eq]
  simp only [pushIdPlus, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  exact chain nr (rightDerivedCompositionNatIso_id_right _ M) key

end WeilConjectures.Etale
end

end
