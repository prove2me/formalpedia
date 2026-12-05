-- Prove2me | Definitions.hex_ca.hex_bd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceClopenComponentHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKQfTraceClopenComponentHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:18:44.391957+00:00
-- url     : https://prove2.me/theorems/cabd8d36-d758-5acd-87d9-3638b5674435
-- title:
--   Clopen supports and finite pushforward
-- statement:
--   `clopenSupportToFinite`: for $j$ both open and closed, $p_*j_!F\cong(j\circ p)_*F$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_79.Def_WeilConjectures_Etale_BaseChangePaste
import Definitions.hex_8e.hex_1b.Def_WeilConjectures_Etale_TraceFlatNaturality
import Definitions.hex_97.hex_2c.Def_WeilConjectures_Etale_TraceFlatPiece
import Definitions.hex_d3.hex_78.Def_WeilConjectures_Etale_TraceFlatStalkComp
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Clopen supports and finite pushforward -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward

/-- For an open and closed `j`, `p_* j_! F` is `(j ≫ p)_* F`. -/
def clopenSupportToFinite {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsClosedImmersion j] (F : SmallEtaleAbelianSheaf Y) :
    (PB (j ≫ p) ⋙ shriek j ⋙ PF p).obj F ⟶ (PB (j ≫ p) ⋙ PF (j ≫ p)).obj F :=
  (PF p).map ((ShriekFin.clopenIso j).hom.app ((PB (j ≫ p)).obj F)) ≫
    (smallEtalePushforwardComp j p).hom.app ((PB (j ≫ p)).obj F)

end WeilConjectures.PoincareDuality.TraceFK


