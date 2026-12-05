-- Prove2me | Definitions.hex_c1.hex_34.Def_WeilConjectures_TraceFormula_CorollaryPNHcConstrHeavy
-- name    : WeilConjectures_TraceFormula_CorollaryPNHcConstrHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:38:11.615991+00:00
-- url     : https://prove2.me/theorems/c134d6ca-1305-5f07-be05-69c7b1157976
-- title:
--   Extension by zero of a sheaf that is locally constant on strata
-- statement:
--   With $j:U\to X$ as in `CorollaryPNHcConstr` and a constructible stratification $S$ of $U$ such that the restriction of $G$ to each stratum is finite locally constant, $j_!G$ is constructible torsion (`isConstructibleTorsion_shriek_of_strat`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Definitions.hex_a4.hex_6d.Def_WeilConjectures_TraceFormula_CorollaryPNHcConstr

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero of a sheaf that is locally constant on strata -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

variable [QuasiSeparatedSpace X] [CompactSpace U]

theorem isConstructibleTorsion_shriek_of_strat {G : SmallEtaleAbelianSheaf U}
    (S : ConstructibleEtaleStratification U)
    (hS : ∀ i : S.ι, IsFiniteLocallyConstant ((smallEtalePullback (S.map i)).obj G)) :
    IsConstructibleTorsion ((shriek j).obj G) := by
  refine isConstructibleTorsion_of_stratification (shriekStrat j S) ?_
  rintro (_ | i)
  · change IsFiniteLocallyConstant
      ((smallEtalePullback (complι j.opensRange)).obj ((shriek j).obj G))
    exact (isFiniteLocallyConstant_iso
      (isZero_pullback_shriek j (complι j.opensRange) G).isoZero).mpr
      (isFiniteLocallyConstant_zero _)
  · change IsFiniteLocallyConstant ((smallEtalePullback (S.map i ≫ j)).obj ((shriek j).obj G))
    have e : (smallEtalePullback (S.map i ≫ j)).obj ((shriek j).obj G) ≅
        (smallEtalePullback (S.map i)).obj G :=
      (smallEtalePullbackComp (S.map i) j).app _ ≪≫
        (smallEtalePullback (S.map i)).mapIso
          (((restrIsoPullback j).app _).symm ≪≫ (asIso ((shriekAdj j).unit.app G)).symm)
    exact (isFiniteLocallyConstant_iso e).mpr (hS i)

end WeilConjectures.TraceFormula.ModEll.PNHc


