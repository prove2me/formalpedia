-- Prove2me | Definitions.hex_1c.hex_da.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Site_Size
-- name    : BombieriLangHeights_Arithmetic_HeightTransfer_Site_Size
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:55.307278+00:00
-- url     : https://prove2.me/theorems/1cdaea2a-d0ac-5c38-9b98-812480c2d288
-- title:
--   Size of a site
-- statement:
--   Holds when every coordinate is algebraic of size at most $g$ over the transcendence basis.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:193

import Mathlib
import Definitions.hex_6b.hex_4e.Def_BombieriLangHeights_AbcStatement_Pair
import Definitions.hex_ac.hex_06.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Site
import Definitions.hex_e5.hex_7f.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_AlgOfSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.HeightTransfer
open MvPolynomial NumberField Module Height IsDedekindDomain
variable {M r : ℕ}

def Site.Size (X : Site M) (g : ℕ) : Prop := ∀ b, Common.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g (X.x ∘ X.T) (X.x b)


