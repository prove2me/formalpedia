-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.reductionRestriction_transferCoeff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:55.580958+00:00
-- url     : https://prove2.me/submissions/18a4a581-4b4f-4d4b-88a3-c9786eac4113

import Mathlib
import Theorems.hex_2c.hex_dc.Thm_WeilConjectures_CurveTrace_Nonreduced_muRestriction_isIso
import Theorems.hex_c9.hex_ea.Thm_WeilConjectures_CurveTrace_Nonreduced_pullback_forgetSupport_transferCoeff
import Theorems.hex_68.hex_08.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_muRestriction_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.reductionRestriction_transferCoeff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.CurveTrace.Nonreduced

local notation "PB" => smallEtalePullback

private theorem rc_sheaf {k : Type} [Field k] [IsAlgClosed k] {X Y Q P : Scheme.{0}}
    (u : X ⟶ Y) (jY : Y ⟶ P) [IsOpenImmersion jY] (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P)
    (h : j ≫ p = u ≫ jY) (hR : reducedOpenMap j ≫ reductionInclusion Q ≫ p = (reducedSourceMap j ≫ u) ≫ jY)
    (c : P ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    (PB (reducedSourceMap j)).map (transferCoeff u jY j p h n) ≫ muRestriction (reducedSourceMap j) n =
      reducedModelCoeff j p ((shriek jY).obj (mu Y n)) ≫
        transferCoeff (reducedSourceMap j ≫ u) jY (reducedOpenMap j) (reductionInclusion Q ≫ p) hR n := by
  let F := (shriek jY).obj (mu Y n)
  have : IsIso (muRestriction jY n) := muRestriction_isIso jY c n hn
  let fs := (shriek jY).map ((asIso (muRestriction jY n)).inv ≫
    ((restrIsoPullback jY).app (mu P n)).inv) ≫ (shriekAdj jY).counit.app (mu P n)
  have hκ : (PB (j ≫ p)).map fs ≫ muRestriction (j ≫ p) n = transferCoeff u jY j p h n :=
    pullback_forgetSupport_transferCoeff u jY j p h c n hn
  have hκr : (PB (reducedOpenMap j ≫ reductionInclusion Q ≫ p)).map fs ≫
      muRestriction (reducedOpenMap j ≫ reductionInclusion Q ≫ p) n =
      transferCoeff (reducedSourceMap j ≫ u) jY (reducedOpenMap j) (reductionInclusion Q ≫ p) hR n :=
    pullback_forgetSupport_transferCoeff (reducedSourceMap j ≫ u) jY (reducedOpenMap j)
      (reductionInclusion Q ≫ p) hR c n hn
  have hT : ∀ (a b : reducedOpen j ⟶ P) (e : a = b), (PB a).map fs ≫ muRestriction a n =
      eqToHom (congrArg (fun f ↦ (PB f).obj F) e) ≫ (PB b).map fs ≫ muRestriction b n := by
    rintro a b rfl
    rw [eqToHom_refl, Category.id_comp]
  have hc' : (PB (reducedSourceMap j)).map (muRestriction (j ≫ p) n) ≫ muRestriction (reducedSourceMap j) n =
      (smallEtalePullbackComp (reducedSourceMap j) (j ≫ p)).inv.app (mu P n) ≫
        muRestriction (reducedSourceMap j ≫ j ≫ p) n :=
    (q2_muRestriction_comp (j ≫ p) (reducedSourceMap j) c n hn).symm
  have hN : (PB (reducedSourceMap j)).map ((PB (j ≫ p)).map fs) ≫
      (smallEtalePullbackComp (reducedSourceMap j) (j ≫ p)).inv.app (mu P n) =
      (smallEtalePullbackComp (reducedSourceMap j) (j ≫ p)).inv.app F ≫
        (PB (reducedSourceMap j ≫ j ≫ p)).map fs :=
    (smallEtalePullbackComp (reducedSourceMap j) (j ≫ p)).inv.naturality fs
  rw [← hκ, ← hκr, Functor.map_comp, Category.assoc, hc', reassoc_of% hN,
    hT (reducedSourceMap j ≫ j ≫ p) (reducedOpenMap j ≫ reductionInclusion Q ≫ p)
      (by rw [← Category.assoc, pullback.condition, Category.assoc])]
  unfold reducedModelCoeff
  exact (Category.assoc _ _ _).symm

private theorem rc_natural {X Q : Scheme.{0}} (j : X ⟶ Q) [IsOpenImmersion j]
    {G G' : SmallEtaleAbelianSheaf X} (κ : G ⟶ G') (z : (compactH j 2).obj G) :
    reductionRestrictionCoeff j G' ((compactH j 2).map κ z) =
      (compactH (reducedOpenMap j) 2).map ((PB (reducedSourceMap j)).map κ) (reductionRestrictionCoeff j G z) := by
  let ι := reductionInclusion Q
  let C := shriekCartesianIso j ι (reducedSourceMap j) (reducedOpenMap j) (IsPullback.of_hasPullback j ι)
  let η := (smallEtalePullbackPushforwardAdjunction ι).unit
  have hU : (shriek j).map κ ≫ η.app ((shriek j).obj G') =
      η.app ((shriek j).obj G) ≫ (smallEtalePushforward ι).map ((PB ι).map ((shriek j).map κ)) :=
    η.naturality ((shriek j).map κ)
  have hC : (PB ι).map ((shriek j).map κ) ≫ C.hom.app G' =
      C.hom.app G ≫ (shriek (reducedOpenMap j)).map ((PB (reducedSourceMap j)).map κ) :=
    C.hom.naturality κ
  change Sheaf.H.map (C.hom.app G') 2 (pullbackCoeff ι (η.app ((shriek j).obj G')) 2
      (Sheaf.H.map ((shriek j).map κ) 2 z)) =
    Sheaf.H.map ((shriek (reducedOpenMap j)).map ((PB (reducedSourceMap j)).map κ)) 2
      (Sheaf.H.map (C.hom.app G) 2 (pullbackCoeff ι (η.app ((shriek j).obj G)) 2 z))
  rw [pullbackCoeff_naturality ι ((shriek j).map κ) ((PB ι).map ((shriek j).map κ)) _ _ hU 2 z,
    ← Sheaf.H.map_comp_apply, hC, Sheaf.H.map_comp_apply]

private theorem rc_read {X Q : Scheme.{0}} (j : X ⟶ Q) [IsOpenImmersion j] (n : ℕ) (w : HcTwo j n) :
    reductionRestriction j n w = (compactH (reducedOpenMap j) 2).map (muRestriction (reducedSourceMap j) n)
      (reductionRestrictionCoeff j (mu X n) w) := rfl

/-- Restriction to the reduction commutes with the transfer coefficients -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k] {X Y Q P : Scheme.{0}}
    (u : X ⟶ Y) (jY : Y ⟶ P) [IsOpenImmersion jY] (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P)
    (h : j ≫ p = u ≫ jY) (hR : reducedOpenMap j ≫ reductionInclusion Q ≫ p = (reducedSourceMap j ≫ u) ≫ jY)
    (c : P ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (z : (compactH j 2).obj ((smallEtalePullback (j ≫ p)).obj ((shriek jY).obj (mu Y n)))) :
    reductionRestriction j n ((compactH j 2).map (transferCoeff u jY j p h n) z) =
      (compactH (reducedOpenMap j) 2).map
        (transferCoeff (reducedSourceMap j ≫ u) jY (reducedOpenMap j) (reductionInclusion Q ≫ p) hR n)
        ((compactH (reducedOpenMap j) 2).map (reducedModelCoeff j p ((shriek jY).obj (mu Y n)))
          (reductionRestrictionCoeff j _ z)) := by
  rw [rc_read, rc_natural, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    rc_sheaf u jY j p h hR c n hn, Functor.map_comp, ConcreteCategory.comp_apply]

end WeilConjectures.CurveTrace.Nonreduced
end

end
