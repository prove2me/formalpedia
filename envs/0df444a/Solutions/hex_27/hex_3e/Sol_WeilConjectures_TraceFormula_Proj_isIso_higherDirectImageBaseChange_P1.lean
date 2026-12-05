-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.isIso_higherDirectImageBaseChange_P1
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:11:11.335491+00:00
-- url     : https://prove2.me/submissions/9226fc3a-1ac2-4d15-ac91-bcd707dedd4d

import Mathlib
import Definitions.hex_50.hex_c6.Def_WeilConjectures_TraceFormula_ProjP1BaseChangeHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.isIso_higherDirectImageBaseChange_P1`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {W Y W' Y' : Scheme.{0}} {f : Y ⟶ W} {q : Y ⟶ P1 (ULift.{0} ℤ)} {c : W ⟶ SZ}
  (hY : IsPullback q f (P1.π (ULift.{0} ℤ)) c) [QuasiCompact f] [QuasiSeparated f]
  {f' : Y' ⟶ W'} [QuasiCompact f'] [QuasiSeparated f'] {g : W' ⟶ W} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [IsClosedImmersion g] [IsLocallyNoetherian W]
  (hW : HasESurj W)

include hY hW in

/-- Proper base change for the projective line -/
theorem _root_.solution (n : ℕ) (G : SmallEtaleAbelianSheaf Y)
    (hG : HenselPair.IsTorsionSheaf G) : IsIso (higherDirectImageBaseChange h n G) := by
  have hP := isConservative_pointSmallEtale_ulift (fun t : W' ↦ algPt W' t) (by
    ext t
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨t, default, algPt_default _ t⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun t : W' ↦
      Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt W' t)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{1}).map (higherDirectImageBaseChange h n G)) := by
    rintro ⟨_, ⟨t⟩⟩
    change IsIso ((Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt W' t))).sheafFiber.map
      (higherDirectImageBaseChange h n G))
    rw [Etale.isIso_map_iff_of_iso (sheafFiberUliftIso _), ConcreteCategory.isIso_iff_bijective]
    exact bijective_sheafFiber_higherDirectImageBaseChange_P1 hY h hW (algPt W' t) n G hG
  exact (hP.jointlyReflectIsomorphisms Ab.{1}).isIso _

end WeilConjectures.TraceFormula.Proj
end

end
