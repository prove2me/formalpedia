-- Prove2me | Definitions.hex_f7.hex_d9.Def_BombieriLangHypersurface_FromEquations
-- name    : BombieriLangHypersurface_FromEquations
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:32.915419+00:00
-- url     : https://prove2.me/theorems/f7d9a77f-dadc-5502-816e-6c6095d17f41
-- title:
--   Bombieri-Lang hypersurface, equations part
-- statement:
--   The conjunction of the general-type and one-hypersurface height statements, both with the bound $g\mapsto \mathrm{ack}(19,g+6)$.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:186

import Mathlib
import Definitions.hex_28.hex_f2.Def_BombieriLangHypersurface_Arithmetic_ProjectiveHeights_GeneralOver
import Definitions.hex_0c.hex_cf.Def_BombieriLangHypersurface_Arithmetic_ProjectiveHeights_OneHypersurfaceOver

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHypersurface

def FromEquations : Prop :=
  (Arithmetic.ProjectiveHeights.GeneralOver fun g => ack 19 (g + 6)) ∧
    Arithmetic.ProjectiveHeights.OneHypersurfaceOver fun g => ack 19 (g + 6)


