-- Prove2me | Definitions.hex_69.hex_9b.Def_WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy6
-- name    : WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy6
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:19:31.051152+00:00
-- url     : https://prove2.me/theorems/699bb9ab-28f5-5a8d-811a-b39e10e1e603
-- title:
--   Vanishing of higher direct images of an extension by zero
-- statement:
--   Assume $p_W$ is an isomorphism and `ShriekFibreVanish p L G'`. Then $\mathrm{Fq}\,(n+1)\,G'=0$ (`isZero_Fq_succ`) and $R^{n+1}p_*(\mathrm{extZeroPull'}\,G')=0$ for every $n$ (`higherDirectImage_shriek_isZero`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L), p. 116 (the excision sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ee.hex_b8.Def_WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy3
import Definitions.hex_f1.hex_bc.Def_WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy4

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing of higher direct images of an extension by zero -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

section Setup

variable {X X' : Scheme.{0}} (p : X' ⟶ X) (L : LocClosed X)

variable {p L} in

lemma isZero_Fq_succ [IsIso (bcW L p)] {G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))}
    (h : ShriekFibreVanish p L G') (n : ℕ) : IsZero (Fq p L (n + 1) G') :=
  isZero_of_restr_of_pullback L.k _ (isZero_restrFq_succ p L n G') (isZero_pullback_Fq h _)

variable {p L} in

theorem higherDirectImage_shriek_isZero [IsIso (bcW L p)]
    {G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))} (h : ShriekFibreVanish p L G')
    (n : ℕ) : IsZero ((higherDirectImage p (n + 1)).obj (extZeroPull' p L G')) :=
  (Functor.map_isZero (smallEtalePushforward L.iZ) (isZero_Fq_succ h n)).of_iso
    (higherDirectImageShriekIso p L _ G')

end Setup

end WeilConjectures.TraceFormula.Additivity


