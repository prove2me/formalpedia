-- Prove2me | Definitions.hex_13.hex_10.Def_WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy5
-- name    : WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy5
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:19:32.451152+00:00
-- url     : https://prove2.me/theorems/13100bda-3722-531d-8197-16e386bd4487
-- title:
--   Pushforward of an extension by zero under fibre vanishing
-- statement:
--   Under `ShriekFibreVanish p L G'`:
--   - `F0Iso`: $\mathrm{Fq}\;0\;G'\cong j_!(p_{W*}G')$ on $Z$;
--   - `pushforwardShriekIso`: $p_*(\mathrm{extZeroPull'}\,G')\cong \mathrm{extZero}(p_{W*}G')$ on $X$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L), p. 116 (the excision sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_ad.Def_WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy1
import Definitions.hex_f1.hex_bc.Def_WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy4

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward of an extension by zero under fibre vanishing -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

section Setup

variable {X X' : Scheme.{0}} (p : X' ⟶ X) (L : LocClosed X)

variable {p L} in

/-- Under fibre vanishing, the direct image `Fq 0 G'` is the extension by zero of `(p_W)_* G'` to `Z`. -/
def F0Iso {G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))} (h : ShriekFibreVanish p L G') :
    Fq p L 0 G' ≅ (shriek L.j).obj ((smallEtalePushforward (bcW L p)).obj G') :=
  have := isIso_shriek_counit_of_isZero L.k (Fq p L 0 G') (isZero_pullback_Fq h 0)
  (asIso ((shriekAdj L.j).counit.app (Fq p L 0 G'))).symm ≪≫
    (shriek L.j).mapIso (restrFqIso p L 0 G' ≪≫ (higherDirectImageZeroIso (bcW L p)).app G')

variable {p L} in

/-- Under fibre vanishing, `p_*` of the extension by zero of `G'` is the extension by zero of `(p_W)_* G'`. -/
def pushforwardShriekIso {G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))}
    (h : ShriekFibreVanish p L G') :
    (smallEtalePushforward p).obj (extZeroPull' p L G') ≅
      L.extZero.obj ((smallEtalePushforward (bcW L p)).obj G') :=
  ((higherDirectImageZeroIso p).app _).symm ≪≫ higherDirectImageShriekIso p L 0 G' ≪≫
    (smallEtalePushforward L.iZ).mapIso (F0Iso h)

end Setup

end WeilConjectures.TraceFormula.Additivity


