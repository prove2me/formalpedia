-- Prove2me | Definitions.hex_d1.hex_48.Def_ErdosSzemeredi_Corollaries_SumProduct_ExplicitConstantsForm_ManyTerms_v2
-- name    : ErdosSzemeredi_Corollaries_SumProduct_ExplicitConstantsForm_ManyTerms_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:25.830228+00:00
-- url     : https://prove2.me/theorems/d148e048-64a6-522b-8bda-ec5991353401
-- title:
--   Sum-product for many terms
-- statement:
--   The many-fold sum-product statement with an explicit constant given by a tower of exponentials.
-- source:
--   alpo.ge/statements_only, ErdosSzemeredi.lean:54

import Mathlib
import Definitions.hex_d7.hex_65.Def_Common_AbcStatement_tower
import Definitions.hex_aa.hex_dd.Def_ErdosSzemeredi_Corollaries_SumProduct_ExplicitConstantsForm_ManyFoldWith_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ErdosSzemeredi
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Module
open scoped Pointwise Classical

def ManyTerms : Prop := ManyFoldWith fun h d n => Common.AbcStatement.tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)


