-- Prove2me | Definitions.hex_3d.hex_4a.Def_WeilConjectures_CurveTrace_PerfectOpenConstructibleBoundsHeavy1
-- name    : WeilConjectures_CurveTrace_PerfectOpenConstructibleBoundsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:41:39.689846+00:00
-- url     : https://prove2.me/theorems/3d4ac586-64f0-5ea6-ad4b-210d56b05aa9
-- title:
--   Extension by zero of a constructible sheaf is finite locally constant at the generic point
-- statement:
--   For a constructible torsion sheaf $L$ on a nonempty open $U$ of an integral scheme $X$, the pullback of $U_!L$ to the generic point is finite locally constant (`lcc_generic_shriek_constructible`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 71.1 (tag 03RW): constructible sheaves, finite locally constant on the strata of a finite partition, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_53.hex_41.Thm_WeilConjectures_CurveTrace_lcc_constructible_field
import Definitions.hex_a6.hex_7b.Def_WeilConjectures_CurveTrace_PerfectOpenConstructibleBounds

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero of a constructible sheaf is finite locally constant at the generic point -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] (U : X.Opens)

theorem lcc_generic_shriek_constructible (L : SmallEtaleAbelianSheaf U.toScheme)
    (hL : IsConstructibleTorsion L) :
    IsFiniteLocallyConstant ((smallEtalePullback (genericMap X)).obj ((shriek U.ι).obj L)) := by
  classical
  by_cases hU : Nonempty U
  · obtain ⟨g, hg⟩ := generic_lift_to_open U
    let e : (smallEtalePullback (genericMap X)).obj ((shriek U.ι).obj L) ≅
        (smallEtalePullback g).obj L :=
      eqToIso (by rw [← hg]) ≪≫ (smallEtalePullbackComp g U.ι).app _ ≪≫
        (smallEtalePullback g).mapIso (((restrIsoPullback U.ι).app _).symm ≪≫
          (asIso ((shriekAdj U.ι).unit.app L)).symm)
    exact (isFiniteLocallyConstant_iso e).mpr
      (WeilConjectures.CurveTrace.lcc_constructible_field (FiniteFields.Etale.isConstructibleTorsion_pullback g hL))
  · have hEmpty : IsEmpty U.toScheme := not_nonempty_iff.mp hU
    have hz : IsZero L := isZero_of_isZero_obj L fun W => by
      have : IsEmpty W.left := ⟨fun w => hEmpty.false (W.hom w)⟩
      exact isZero_obj_of_isEmpty L W
    have hz' := (smallEtalePullback (genericMap X)).map_isZero ((shriek U.ι).map_isZero hz)
    exact (isFiniteLocallyConstant_iso (hz'.isoZero)).mpr (isFiniteLocallyConstant_zero _)

variable {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

end WeilConjectures.CurveTrace


