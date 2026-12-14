-- Prove2me | solution 1 for Renneson.FormalCuts.Four.certified
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:22:47.121455+00:00
-- url     : https://prove2.me/submissions/aaabb7df-9f6c-4d91-a90c-17e5acb3e951

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

section -- FormalCuts.SignFour
namespace FormalCuts.Four

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false

set_option maxHeartbeats 100000000 in
theorem certified : verify witness poly = true := by decide +kernel

end FormalCuts.Four
end

end Renneson

theorem solution : type_of% @Renneson.FormalCuts.Four.certified := @Renneson.FormalCuts.Four.certified
