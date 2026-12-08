-- Prove2me | Definitions.hex_3f.hex_26.Def_PolynomialValues_Sectors_v2
-- name    : PolynomialValues_Sectors_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:34.325821+00:00
-- url     : https://prove2.me/theorems/3f261f7b-d07f-52a3-abb8-eb651424ac6e
-- title:
--   Sector conjectures
-- statement:
--   The conjunction of the degree two statement for sectors and the sector packing statement.
-- source:
--   alpo.ge/statements_only, PolynomialValues.lean:50

import Mathlib
import Definitions.hex_0d.hex_70.Def_PolynomialValues_Arithmetic_Deduction_AnySector_DegreeTwo_v2
import Definitions.hex_86.hex_f6.Def_PolynomialValues_Arithmetic_Deduction_SectorPacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PolynomialValues

def Sectors : Prop :=
  Arithmetic.Deduction.AnySector.DegreeTwo ∧ Arithmetic.Deduction.SectorPacking


