-- Prove2me | Definitions.hex_9f.hex_92.Def_ErdosSzemeredi_Corollaries_SumProduct_ExplicitConstantsForm_ThreeSets_v2
-- name    : ErdosSzemeredi_Corollaries_SumProduct_ExplicitConstantsForm_ThreeSets_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:32.350131+00:00
-- url     : https://prove2.me/theorems/9f924a21-6c14-5692-8d46-95f29e0284ce
-- title:
--   Sum-product for three sets
-- statement:
--   The sum-product statement with an explicit threshold given by a tower of exponentials.
-- source:
--   alpo.ge/statements_only, ErdosSzemeredi.lean:52

import Mathlib
import Definitions.hex_d7.hex_65.Def_Common_AbcStatement_tower
import Definitions.hex_18.hex_f6.Def_ErdosSzemeredi_Corollaries_SumProduct_ExplicitConstantsForm_SumProductWith_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ErdosSzemeredi
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Module
open scoped Pointwise Classical

def ThreeSets : Prop := SumProductWith fun d n => Common.AbcStatement.tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)


