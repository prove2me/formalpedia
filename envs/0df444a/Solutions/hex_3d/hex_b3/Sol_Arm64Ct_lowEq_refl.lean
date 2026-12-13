-- Prove2me | solution 1 for Arm64Ct.lowEq_refl
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:45:00.004886+00:00
-- url     : https://prove2.me/submissions/68456082-2367-4d27-8858-fe5da3ad3edd

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part A of the Arm64Ct proof library: steps, runs, traces, low equivalence. -/

namespace Arm64Ct.PartA

open Arm64 Arm64Ct

/-! ## 1. Steps, runs and traces -/

/-! ## 2. Low equivalence -/

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end Arm64Ct.PartA

end
end

section
section
namespace Arm64Ct.DevA

theorem lowEq_refl_dev : type_of% @Arm64Ct.PartA.lowEq_refl := @Arm64Ct.PartA.lowEq_refl

end Arm64Ct.DevA

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution (S : Secrets) (s : State) : LowEq S s s := by
  apply Arm64Ct.DevA.lowEq_refl_dev <;> assumption

end
