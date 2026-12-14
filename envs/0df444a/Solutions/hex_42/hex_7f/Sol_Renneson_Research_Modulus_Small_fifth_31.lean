-- Prove2me | solution 1 for Renneson.Research.Modulus.Small.fifth_31
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:44:47.792403+00:00
-- url     : https://prove2.me/submissions/c6fcb17e-db55-41a2-ab9a-dee3d380b627

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
/-! The kernel check of `classified m` is split into chunks of the
level-3 anchored prefixes, so that no single declaration holds the whole
enumeration in the kernel's caches. Each chunk is checked by `decide +kernel`. -/

namespace Renneson.Research.Modulus.Small

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem fifth_31_all_split {α : Type} (l : List α) (f : α → Bool) (c : ℕ) :
    l.all f = ((l.take c).all f && (l.drop c).all f) := by
  rw [← List.all_append, List.take_append_drop]

theorem fifth_31_unfold : classified 31 = (anchored 31 3).all (fun pre : List ℕ => ((List.range' (pre.getLast?.getD 0 + 1) (31 - (pre.getLast?.getD 0 + 1))).filterMap fun x => if accepts 31 (pre ++ [x]) then some (pre ++ [x]) else none).all fun xs => binaryTest 31 xs || !liftTest 31 xs) := by
  unfold classified
  rw [anchored, List.all_flatMap]
theorem fifth_31_part0 : ((anchored 31 3).take 450).all (fun pre : List ℕ => ((List.range' (pre.getLast?.getD 0 + 1) (31 - (pre.getLast?.getD 0 + 1))).filterMap fun x => if accepts 31 (pre ++ [x]) then some (pre ++ [x]) else none).all fun xs => binaryTest 31 xs || !liftTest 31 xs) = true := by decide +kernel
theorem fifth_31_part1 : (((anchored 31 3).drop 450).take 450).all (fun pre : List ℕ => ((List.range' (pre.getLast?.getD 0 + 1) (31 - (pre.getLast?.getD 0 + 1))).filterMap fun x => if accepts 31 (pre ++ [x]) then some (pre ++ [x]) else none).all fun xs => binaryTest 31 xs || !liftTest 31 xs) = true := by decide +kernel
theorem fifth_31_part2 : ((((anchored 31 3).drop 450).drop 450).take 450).all (fun pre : List ℕ => ((List.range' (pre.getLast?.getD 0 + 1) (31 - (pre.getLast?.getD 0 + 1))).filterMap fun x => if accepts 31 (pre ++ [x]) then some (pre ++ [x]) else none).all fun xs => binaryTest 31 xs || !liftTest 31 xs) = true := by decide +kernel
theorem fifth_31_part3 : ((((anchored 31 3).drop 450).drop 450).drop 450).all (fun pre : List ℕ => ((List.range' (pre.getLast?.getD 0 + 1) (31 - (pre.getLast?.getD 0 + 1))).filterMap fun x => if accepts 31 (pre ++ [x]) then some (pre ++ [x]) else none).all fun xs => binaryTest 31 xs || !liftTest 31 xs) = true := by decide +kernel
theorem fifth_31 : classified 31 = true := by
  rw [fifth_31_unfold, fifth_31_all_split (anchored 31 3) _ 450, fifth_31_all_split ((anchored 31 3).drop 450) _ 450, fifth_31_all_split (((anchored 31 3).drop 450).drop 450) _ 450, fifth_31_part0, fifth_31_part1, fifth_31_part2, fifth_31_part3]
  rfl

end Renneson.Research.Modulus.Small

theorem solution : type_of% @Renneson.Research.Modulus.Small.fifth_31 := @Renneson.Research.Modulus.Small.fifth_31
