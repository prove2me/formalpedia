-- Prove2me | Definitions.hex_4f.hex_26.Def_WeilConjectures_Etale_TraceFlatFiniteTraceComposition
-- name    : WeilConjectures_Etale_TraceFlatFiniteTraceComposition
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:18:36.045332+00:00
-- url     : https://prove2.me/theorems/4f266240-0b76-5a06-a90a-1cbcd4554306
-- title:
--   The comparison map for traces of a composite
-- statement:
--   For finite flat finitely presented $f:X\to Y$, $g:Y\to Z$ and $F$ on $Z_{ét}$, `compTraceInput f g F` is the isomorphism $(g\circ f)_*(g\circ f)^{*}F\cong g_*f_*f^{*}g^{*}F$ (private).
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Théorème 6.2.3: trace morphism $\mathrm{Tr}_f:f_!f^*F\to F$ for quasi-finite separated flat morphisms of finite presentation, functorial, compatible with base change and composition, p. 270 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_79.Def_WeilConjectures_Etale_BaseChangePaste
import Definitions.hex_ac.hex_cf.Def_WeilConjectures_Etale_TraceFlatCompositionSum
import Definitions.hex_d1.hex_40.Def_WeilConjectures_Etale_TraceFlatDegreeZero
import Definitions.hex_d3.hex_78.Def_WeilConjectures_Etale_TraceFlatStalkComp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The comparison map for traces of a composite -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale GrothendieckTopology

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
  [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]

/-- The comparison of `(g∘f)_* (g∘f)^* F` with `g_* f_* f^* g^* F`. -/
private abbrev compTraceInput (F : SmallEtaleAbelianSheaf Z) :=
  (PF (f ≫ g)).map ((smallEtalePullbackComp f g).hom.app F) ≫
    (smallEtalePushforwardComp f g).inv.app ((PB f).obj ((PB g).obj F))

end WeilConjectures.Etale.TraceFlat


