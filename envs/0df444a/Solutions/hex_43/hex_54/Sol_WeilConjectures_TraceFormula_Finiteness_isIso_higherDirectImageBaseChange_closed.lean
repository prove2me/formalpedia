-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isIso_higherDirectImageBaseChange_closed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:38.735649+00:00
-- url     : https://prove2.me/submissions/b717db5e-6a3f-4d03-b7c0-be712b7dd2f0

import Mathlib
import Definitions.hex_e1.hex_aa.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isIso_higherDirectImageBaseChange_closed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Geom

variable {A A' : Type}
  [CommRing A]
  [CommRing A']
  [Algebra A A']
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]

end Geom

section Iso

open ProLim CohPb

variable (K : Type) [Field K] [PerfectField K] {A A' : Type} [CommRing A] [CommRing A']
  [Algebra A A'] [Algebra K A] [Algebra.FiniteType K A]
  (hA : Function.Surjective (algebraMap A A'))

include K hA in

/-- Higher direct images of the projective line commute with closed base change -/
theorem _root_.solution (q : ℕ) (G : SmallEtaleAbelianSheaf (P1 A))
    (hG : HenselPair.IsTorsionSheaf G) :
    IsIso (higherDirectImageBaseChange (P1.isPullback_bcMap A A') q G) := by
  have hP := isConservative_pointSmallEtale_ulift (fun t : Spec (.of A') ↦ algPt _ t) (by
    ext t
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨t, default, algPt_default _ t⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun t : Spec (.of A') ↦
      Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt _ t)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{1}).map
        (higherDirectImageBaseChange (P1.isPullback_bcMap A A') q G)) := by
    rintro ⟨_, ⟨t⟩⟩
    change IsIso ((Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt _ t))).sheafFiber.map
      (higherDirectImageBaseChange (P1.isPullback_bcMap A A') q G))
    rw [isIso_map_iff_of_iso (sheafFiberUliftIso _), ConcreteCategory.isIso_iff_bijective]
    exact bijective_sheafFiber_higherDirectImageBaseChange_closed K hA (algPt _ t) q G hG
  exact (hP.jointlyReflectIsomorphisms Ab.{1}).isIso _

end Iso

end WeilConjectures.TraceFormula.Finiteness
end

end
