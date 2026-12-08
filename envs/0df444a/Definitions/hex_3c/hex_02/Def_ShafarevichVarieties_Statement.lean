-- Prove2me | Definitions.hex_3c.hex_02.Def_ShafarevichVarieties_Statement
-- name    : ShafarevichVarieties_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:03.216589+00:00
-- url     : https://prove2.me/theorems/3c02eacd-10ef-5c0b-a2cb-1b2fc4999bad
-- title:
--   Shafarevich varieties conjecture package
-- statement:
--   The conjunction of the hypersurface statements and the varieties statement.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:240

import Mathlib
import Definitions.hex_8d.hex_6d.Def_ShafarevichVarieties_Hypersurfaces
import Definitions.hex_d8.hex_b6.Def_ShafarevichVarieties_Varieties

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties

def Statement : Prop :=
  Hypersurfaces ∧ Varieties


