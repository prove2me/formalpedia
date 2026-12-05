-- Prove2me | solution 1 for WeilConjectures.Etale.derivedPushCompositionNatIso_id_left
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:25:55.240685+00:00
-- url     : https://prove2.me/submissions/25338950-be1a-4b98-8f6d-16c273591fd4

import Mathlib
import Theorems.hex_26.hex_6b.Thm_WeilConjectures_CurveTrace_GaloisPush_pushComp_id_left
import Theorems.hex_95.hex_b7.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_hom_eq
import Theorems.hex_b6.hex_08.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_naturality_left
import Theorems.hex_82.hex_03.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_eqToIso_pushforward
import Theorems.hex_3b.hex_d4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_trans
import Theorems.hex_19.hex_af.Thm_WeilConjectures_Homological_rightDerivedCompositionNatIso_id_left

attribute [local instance] WeilConjectures.Homological.o3bc5gb1IdPresInjA WeilConjectures.Etale.o3bc5gb1PreservesInjective WeilConjectures.Etale.o3bc5gb1IdPreservesInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedPushCompositionNatIso_id_left`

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

open WeilConjectures.Etale.DerivedPushCocycle (derivedPushCompositionNatIso_hom_eq rightDerivedOfNatIso_trans rightDerivedOfNatIso_eqToIso_pushforward rightDerivedCompositionNatIso_naturality_left)
open WeilConjectures.CurveTrace.GaloisPush (pushComp_id_left)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma chain {𝒞 : Type*} [Category* 𝒞] {a b c c' d e f : 𝒞} {s : a ⟶ b} {x : b ⟶ c}
    {y : c ⟶ d} {p : d ⟶ e} {q : e ⟶ f} {z : b ⟶ c'} {w : c' ⟶ d} {r : c' ⟶ f} {t : a ⟶ f}
    (nr : z ≫ w = x ≫ y) (idr : w ≫ p ≫ q = r) (key : s ≫ z ≫ r = t) :
    s ≫ x ≫ y ≫ p ≫ q = t := by
  rw [← key, ← idr, ← reassoc_of% nr]

variable {X Y : Scheme.{0}}

/-- Normalization of the composition of derived pushforwards on the left -/
theorem _root_.solution (f : X ⟶ Y)
    (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (derivedPushCompositionNatIso (𝟙 X) f).hom.app M ≫
        (derivedPush f).map ((pushIdPlus X).hom.app M) =
      (eqToHom (congrArg (fun m ↦ derivedPush m) (Category.id_comp f))).app M := by
  have e : (smallEtalePushforwardComp (𝟙 X) f).symm ≪≫
      Functor.isoWhiskerRight (smallEtalePushforwardId X) (smallEtalePushforward f) ≪≫
      Functor.leftUnitor (smallEtalePushforward f) =
      eqToIso (congrArg smallEtalePushforward (Category.id_comp f)) := by
    refine Iso.ext (NatTrans.ext (funext fun H ↦ ?_))
    simpa using pushComp_id_left f H
  have key := congrArg (fun t ↦ (rightDerivedOfNatIso t).hom.app M) e
  simp only [rightDerivedOfNatIso_trans, Iso.trans_hom, NatTrans.comp_app] at key
  rw [rightDerivedOfNatIso_eqToIso_pushforward (Category.id_comp f)] at key
  have nl := congr_app (rightDerivedCompositionNatIso_naturality_left
    (smallEtalePushforward f) (smallEtalePushforwardId X)) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at nl
  rw [derivedPushCompositionNatIso_hom_eq]
  simp only [pushIdPlus, Iso.trans_hom, NatTrans.comp_app, Category.assoc, Functor.map_comp]
  have idl := rightDerivedCompositionNatIso_id_left (smallEtalePushforward f) M
  rw [Functor.map_comp] at idl
  exact chain nl idl key

end WeilConjectures.Etale
end

end
