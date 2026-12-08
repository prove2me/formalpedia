-- Prove2me | Definitions.hex_6d.hex_c6.Def_ErdosSzemeredi_Statement_v2
-- name    : ErdosSzemeredi_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:44.928171+00:00
-- url     : https://prove2.me/theorems/6dc65560-6144-52e2-aa72-41af8a70b2dc
-- title:
--   Erdos-Szemeredi sum-product statement
-- statement:
--   The conjunction of the three-set and many-term explicit sum-product statements.
-- source:
--   alpo.ge/statements_only, ErdosSzemeredi.lean:60

import Mathlib
import Definitions.hex_d1.hex_48.Def_ErdosSzemeredi_Corollaries_SumProduct_ExplicitConstantsForm_ManyTerms_v2
import Definitions.hex_9f.hex_92.Def_ErdosSzemeredi_Corollaries_SumProduct_ExplicitConstantsForm_ThreeSets_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ErdosSzemeredi

def Statement : Prop :=
  Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets ∧ Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms


