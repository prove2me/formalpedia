-- Prove2me | Definitions.hex_80.hex_57.Def_WeilConjectures_CurveTrace_PerfectGodementQuotientColimits
-- name    : WeilConjectures_CurveTrace_PerfectGodementQuotientColimits
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:16.390325+00:00
-- url     : https://prove2.me/theorems/8057db03-0f84-5d64-bfac-f2e02cc272e1
-- title:
--   Godement steps and quotients preserve finite colimits
-- statement:
--   The Godement step, the quotient and its iterates preserve finite colimits (instances); `quotientColimitIso`: the quotient as a pointwise cokernel.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient
import Definitions.hex_a5.hex_c0.Def_WeilConjectures_CurveTrace_PointwiseCokernelColimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Godement steps and quotients preserve finite colimits -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0})

/-- The Godement step preserves finite colimits. Registered as an instance. -/
instance step_preservesFiniteColimits : PreservesFiniteColimits (step X) := by
  change PreservesFiniteColimits (fibres X ⋙ familySkyscrapers X)
  exact comp_preservesFiniteColimits _ _

/-- The Godement quotient as the colimit of a pointwise cokernel diagram. -/
def quotientColimitIso : quotient X ≅ pointwiseCokernelDiagram (unit X) ⋙ colim :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro F H f
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply (cancel_epi (cokernel.π ((unit X).app F))).1
    change cokernel.π ((unit X).app F) ≫ (quotient X).map f =
      colimit.ι ((pointwiseCokernelDiagram (unit X)).obj F) WalkingParallelPair.one ≫
        colim.map ((pointwiseCokernelDiagram (unit X)).map f)
    rw [colimit.ι_map]
    simp only [quotient, cokernel.π_desc]
    rfl)

/-- The Godement quotient preserves finite colimits. Registered as an instance. -/
instance quotient_preservesFiniteColimits : PreservesFiniteColimits (quotient X) := by
  haveI := pointwiseCokernel_preservesFiniteColimits (unit X)
  exact preservesFiniteColimits_of_natIso (quotientColimitIso X).symm

/-- Iterated Godement quotients preserve finite colimits. Registered as an instance. -/
instance quotientIter_preservesFiniteColimits (q : ℕ) :
    PreservesFiniteColimits (quotientIter X q) := by
  induction q with
  | zero => change PreservesFiniteColimits (𝟭 _); infer_instance
  | succ q ih =>
    letI := ih
    change PreservesFiniteColimits (quotientIter X q ⋙ quotient X)
    exact comp_preservesFiniteColimits _ _

end WeilConjectures.CurveTrace.Godement


