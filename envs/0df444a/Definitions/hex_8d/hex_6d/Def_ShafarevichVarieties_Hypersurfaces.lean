-- Prove2me | Definitions.hex_8d.hex_6d.Def_ShafarevichVarieties_Hypersurfaces
-- name    : ShafarevichVarieties_Hypersurfaces
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:36.840251+00:00
-- url     : https://prove2.me/theorems/8d6d9669-19b7-505f-a1ca-8fe6c08b90b0
-- title:
--   Shafarevich for hypersurfaces
-- statement:
--   The conjunction of the counting statement and the Szpiro type bound for hypersurface forms.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:234

import Mathlib
import Definitions.hex_c4.hex_7c.Def_ShafarevichVarieties_SmoothHypersurfaces_EffectiveCase_Count

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties

def Hypersurfaces : Prop :=
  SmoothHypersurfaces.EffectiveCase.Count ∧ SmoothHypersurfaces.EffectiveCase.Szpiro


