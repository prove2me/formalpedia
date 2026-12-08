-- Prove2me | Definitions.hex_d8.hex_b6.Def_ShafarevichVarieties_Varieties
-- name    : ShafarevichVarieties_Varieties
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:50.342996+00:00
-- url     : https://prove2.me/theorems/d8b64a8c-8425-539f-a6f0-5b3184b810b3
-- title:
--   Shafarevich for varieties
-- statement:
--   The statement that the general case holds for projective varieties.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:237

import Mathlib
import Definitions.hex_99.hex_ab.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralCase_General

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties

def Varieties : Prop :=
  ProjectiveVarieties.GeneralCase.General


