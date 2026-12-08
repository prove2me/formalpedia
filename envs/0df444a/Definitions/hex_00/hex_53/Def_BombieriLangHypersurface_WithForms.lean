-- Prove2me | Definitions.hex_00.hex_53.Def_BombieriLangHypersurface_WithForms
-- name    : BombieriLangHypersurface_WithForms
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:13.079044+00:00
-- url     : https://prove2.me/theorems/0053163e-33e7-5c42-be0d-69408bd27dfd
-- title:
--   Bombieri-Lang hypersurface, forms part
-- statement:
--   The one-hypersurface divisorial statement with the bound $g\mapsto \mathrm{ack}(17,g+5)$.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:184

import Mathlib
import Definitions.hex_fd.hex_2d.Def_BombieriLangHypersurface_Arithmetic_DivisorialModels_OneHypersurface

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHypersurface

def WithForms : Prop := Arithmetic.DivisorialModels.OneHypersurface fun g => ack 17 (g + 5)


