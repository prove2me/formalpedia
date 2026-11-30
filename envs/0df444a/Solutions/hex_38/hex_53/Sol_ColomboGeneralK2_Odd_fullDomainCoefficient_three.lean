-- Prove2me | solution 1 for ColomboGeneralK2.Odd.fullDomainCoefficient_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:22:12.250147+00:00
-- url     : https://prove2.me/submissions/29e95a9a-870b-445a-9f22-f0338ffa31d1

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution :
    fullDomainCoefficient 3 = (6 : Real)⁻¹ := by
  norm_num [fullDomainCoefficient, Nat.factorial]
end ColomboGeneralK2.Odd
