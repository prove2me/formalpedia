-- Prove2me | Definitions.hex_8b.hex_d2.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosedHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessFiniteClosedHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:06.835714+00:00
-- url     : https://prove2.me/theorems/8bd251cc-d665-56e0-ac09-e36f20b87e4a
-- title:
--   Constructible sheaves on affine schemes are locally constant on strata
-- statement:
--   For $Y$ affine and $G$ constructible torsion, there is a constructible étale stratification on whose strata $G$ is finite locally constant (`exists_stratification_of_isAffine`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e8.hex_c4.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_pullback_stratum
import Definitions.hex_1f.hex_2b.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructible sheaves on affine schemes are locally constant on strata -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

theorem exists_stratification_of_isAffine {Y : Scheme.{u}} [IsAffine Y]
    {G : SmallEtaleAbelianSheaf Y} (hG : IsConstructibleTorsion G) :
    ∃ S : ConstructibleEtaleStratification Y,
      ∀ k : S.ι, IsFiniteLocallyConstant ((smallEtalePullback (S.map k)).obj G) := by
  let U : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  obtain ⟨S, hS⟩ := hG U
  let q : Y ⟶ U.1.toScheme := Y.topIso.inv
  refine ⟨S.pullback q, fun k ↦ ?_⟩
  have h := isFiniteLocallyConstant_pullback_stratum q S hS k
  have hq : q ≫ U.1.ι = 𝟙 Y := Y.toIso_inv_ι
  let e : (smallEtalePullback q).obj ((smallEtalePullback U.1.ι).obj G) ≅ G :=
    ((smallEtalePullbackComp q U.1.ι).app G).symm ≪≫
      eqToIso (by rw [hq]) ≪≫ (smallEtalePullbackId Y).app G
  exact (isFiniteLocallyConstant_iso ((smallEtalePullback _).mapIso e)).mp h

end WeilConjectures.TraceFormula.Finiteness


