-- Prove2me | Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
-- name    : WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:39:27.896322+00:00
-- url     : https://prove2.me/theorems/a30df92a-e89f-5810-957c-3421067b9a7a
-- title:
--   Pullback of Godement sections followed by a coefficient map
-- statement:
--   For an isomorphism of schemes $f:X\to Y$ and $a:f^{*}F\to H$: `strictPullbackCoefficient`: global sections of the Godement complex of $F$ pulled back, then pushed along $a$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_7b.hex_da.Def_WeilConjectures_CurveTrace_PerfectHomotopyPullbackFactors
import Definitions.hex_64.hex_7e.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerivedNaturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback of Godement sections followed by a coefficient map -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  (F : SmallEtaleAbelianSheaf Y) {H : SmallEtaleAbelianSheaf X}
  (a : (smallEtalePullback f).obj F ⟶ H)

/-- Pulled-back Godement sections followed by a coefficient map. -/
def strictPullbackCoefficient : sectionsPlus Y F ⟶ sectionsPlus X H :=
  strictSectionsPullback f F ≫
    CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map (Normalized.plusCoefficientMap X a)

end WeilConjectures.CurveTrace.Godement


