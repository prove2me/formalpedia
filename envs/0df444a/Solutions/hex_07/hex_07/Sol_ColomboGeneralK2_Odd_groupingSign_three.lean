-- Prove2me | solution 1 for ColomboGeneralK2.Odd.groupingSign_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:22:27.296706+00:00
-- url     : https://prove2.me/submissions/02d7fa5f-bfa6-4eb9-8970-2add491a5b48

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution : groupingSign 3 = -1 := by
  norm_num [groupingSign, Nat.choose]
end ColomboGeneralK2.Odd
