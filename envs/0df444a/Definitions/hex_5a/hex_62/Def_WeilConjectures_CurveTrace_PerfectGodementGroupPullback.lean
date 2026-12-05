-- Prove2me | Definitions.hex_5a.hex_62.Def_WeilConjectures_CurveTrace_PerfectGodementGroupPullback
-- name    : WeilConjectures_CurveTrace_PerfectGodementGroupPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:39.835317+00:00
-- url     : https://prove2.me/theorems/5a624114-7b5a-5f3d-b238-2c2f9688fdf4
-- title:
--   Group complexes under pullback along an isomorphism
-- statement:
--   For an isomorphism $f:X\to Y$ and $F$ killed by $n$ with a $G$-action: `groupNatPullback`, `groupPullback`: the induced maps from the group complex of $F$ to that of $f^{*}F$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_65.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackComplex
import Definitions.hex_ac.hex_a4.Def_WeilConjectures_CurveTrace_PerfectLiftActionComplexMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Group complexes under pullback along an isomorphism -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  (F : SmallEtaleAbelianSheaf Y) (n : ℕ) (hF : n • 𝟙 F = 0)
  {G : Type} [Monoid G] (ρ : G →* End F)

/-- The map of `ℕ`-indexed group complexes along an isomorphism. -/
def groupNatPullback : Normalized.groupComplexNat Y F n hF ρ ⟶
    Normalized.groupComplexNat X ((smallEtalePullback f).obj F) n
      (TorsionActions.mapKilled (smallEtalePullback f) n F hF)
      (TorsionActions.mappedAction (smallEtalePullback f) F ρ) :=
  TorsionActions.liftComplexMap n (Normalized.natTermKilled Y F n hF)
    (Normalized.natTermKilled X ((smallEtalePullback f).obj F) n
      (TorsionActions.mapKilled (smallEtalePullback f) n F hF))
    (Normalized.natAction Y F ρ)
    (Normalized.natAction X ((smallEtalePullback f).obj F)
      (TorsionActions.mappedAction (smallEtalePullback f) F ρ))
    (natSectionsPullback f F) (fun g => (natSectionsPullback_naturality f (ρ g)).symm)

/-- The map of group complexes along an isomorphism. -/
def groupPullback : Normalized.groupComplex Y F n hF ρ ⟶
    Normalized.groupComplex X ((smallEtalePullback f).obj F) n
      (TorsionActions.mapKilled (smallEtalePullback f) n F hF)
      (TorsionActions.mappedAction (smallEtalePullback f) F ρ) :=
  extendMap (groupNatPullback f F n hF ρ) ComplexShape.embeddingUpNat

end WeilConjectures.CurveTrace.Godement


