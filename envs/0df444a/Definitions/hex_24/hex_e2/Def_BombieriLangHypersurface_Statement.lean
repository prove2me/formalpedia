-- Prove2me | Definitions.hex_24.hex_e2.Def_BombieriLangHypersurface_Statement
-- name    : BombieriLangHypersurface_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:00:52.329912+00:00
-- url     : https://prove2.me/theorems/24e26dd3-2da5-5be4-a2e9-928319347241
-- title:
--   Bombieri-Lang hypersurface statement
-- statement:
--   The combined claim: the forms part, the equations part, and existence of sized data.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:190

import Mathlib
import Definitions.hex_e0.hex_b3.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_SizedDataExist
import Definitions.hex_f7.hex_d9.Def_BombieriLangHypersurface_FromEquations
import Definitions.hex_00.hex_53.Def_BombieriLangHypersurface_WithForms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHypersurface

def Statement : Prop := WithForms ∧ FromEquations ∧ Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist


