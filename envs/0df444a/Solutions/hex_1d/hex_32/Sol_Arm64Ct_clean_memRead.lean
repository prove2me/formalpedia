-- Prove2me | solution 1 for Arm64Ct.clean_memRead
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:43:44.585496+00:00
-- url     : https://prove2.me/submissions/7c4300b8-42f9-44e8-a492-2e899d7a447e

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part A of the Arm64Ct proof library: steps, runs, traces, low equivalence. -/

namespace Arm64Ct.PartA

open Arm64 Arm64Ct

/-! ## 1. Steps, runs and traces -/

theorem clean_memRead (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

/-! ## 2. Low equivalence -/

end Arm64Ct.PartA

end
end

section
section
namespace Arm64Ct.DevA

theorem clean_memRead_dev : type_of% @Arm64Ct.PartA.clean_memRead := @Arm64Ct.PartA.clean_memRead

end Arm64Ct.DevA

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  apply Arm64Ct.DevA.clean_memRead_dev <;> assumption

end
