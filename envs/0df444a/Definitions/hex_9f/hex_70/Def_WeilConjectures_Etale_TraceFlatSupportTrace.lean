-- Prove2me | Definitions.hex_9f.hex_70.Def_WeilConjectures_Etale_TraceFlatSupportTrace
-- name    : WeilConjectures_Etale_TraceFlatSupportTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:51.394961+00:00
-- url     : https://prove2.me/theorems/9f7062fc-6ad0-59fc-97c8-e52eefbf2fdf
-- title:
--   From a supported pushforward to the ambient one
-- statement:
--   Let $j:U\to P$ be an open immersion and $p:P\to Y$ finite (universe $0$); for an abelian sheaf $F$ on $Y_{ét}$ consider $j_!(p\circ j)^{*}F$ and the forget-support map $j_!(p\circ j)^{*}F\to p^{*}F$, with $p$ finite and $p\circ j$ flat of finite presentation. `supportedToAmbient j p`: the map $p_*j_!(p\circ j)^{*}\to p_*p^{*}$ induced by forgetting support.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_ea.hex_55.Def_WeilConjectures_Etale_TraceFlatRealization
import Definitions.hex_8e.hex_1b.Def_WeilConjectures_Etale_TraceFlatNaturality
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # From a supported pushforward to the ambient one -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite


namespace WeilConjectures.Etale.TraceFlat

variable {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]

local notation "S" => (smallEtalePullback (j ≫ p) ⋙ shriek j) ⋙ smallEtalePushforward p
local notation "H" => smallEtalePullback p ⋙ smallEtalePushforward p

/-- The map `p_* j_! (j ≫ p)^* ⟶ p_* p^*` forgetting support. -/
def supportedToAmbient : S ⟶ H :=
  Functor.whiskerRight (forgetSupport j p) (smallEtalePushforward p)

variable (F : SmallEtaleAbelianSheaf Y)

end WeilConjectures.Etale.TraceFlat


