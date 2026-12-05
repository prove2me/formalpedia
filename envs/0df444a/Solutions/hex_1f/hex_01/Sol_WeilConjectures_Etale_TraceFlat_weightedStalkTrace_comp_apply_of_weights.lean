-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.weightedStalkTrace_comp_apply_of_weights
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:01.096057+00:00
-- url     : https://prove2.me/submissions/380f4928-b523-4c95-a595-da59b0efa46d

import Mathlib
import Definitions.hex_ac.hex_cf.Def_WeilConjectures_Etale_TraceFlatCompositionSum

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.weightedStalkTrace_comp_apply_of_weights`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Z)

variable [IsAlgClosed K] [IsFinite f] [IsFinite g] (F : SmallEtaleAbelianSheaf Z)

set_option backward.isDefEq.respectTransparency.types false in

/-- The weighted stalk trace of a composite as an iterated sum -/
theorem _root_.solution
    (hWeight : ∀ (t : FibPt g s) (w : FibPt f t.val),
      fibreWeight (f ≫ g) s (fibPtCompEquiv f g s ⟨t, w⟩) =
        fibreWeight g s t * fibreWeight f t.val w)
    (z : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((smallEtalePushforward (f ≫ g)).obj ((smallEtalePullback (f ≫ g)).obj F)))) :
    weightedStalkTrace (f ≫ g) s F (fibreWeight (f ≫ g) s) z =
      ∑ᶠ t : FibPt g s, fibreWeight g s t •
        ∑ᶠ w : FibPt f t.val, fibreWeight f t.val w •
          traceComponent (f ≫ g) s F (fibPtCompEquiv f g s ⟨t, w⟩) z := by
  classical
  let : Finite (FibPt g s) := fibPt_finite
  let : ∀ t : FibPt g s, Finite (FibPt f t.val) := fun _ ↦ fibPt_finite
  let : Finite (FibPt (f ≫ g) s) := fibPt_finite
  let : Fintype (FibPt g s) := Fintype.ofFinite _
  let : ∀ t : FibPt g s, Fintype (FibPt f t.val) := fun _ ↦ Fintype.ofFinite _
  let : Fintype (FibPt (f ≫ g) s) := Fintype.ofFinite _
  let a (t : FibPt (f ≫ g) s) := fibreWeight (f ≫ g) s t • traceComponent (f ≫ g) s F t z
  have hsum : weightedStalkTrace (f ≫ g) s F (fibreWeight (f ≫ g) s) z = ∑ t, a t := by
    rw [weightedStalkTrace, finsum_eq_sum_of_fintype]
    erw [AddCommGrpCat.sum_apply']
    exact Finset.sum_congr rfl (fun t _ ↦ AddMonoidHom.nsmul_apply _ _ _)
  rw [hsum, ← Fintype.sum_equiv (fibPtCompEquiv f g s) _ a (fun _ ↦ rfl),
    Fintype.sum_sigma, finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro t _
  rw [finsum_eq_sum_of_fintype, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only [a]
  rw [hWeight, mul_smul]

end WeilConjectures.Etale.TraceFlat
end

end
