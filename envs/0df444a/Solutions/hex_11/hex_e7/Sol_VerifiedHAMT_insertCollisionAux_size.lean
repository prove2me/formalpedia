-- Prove2me | solution 1 for VerifiedHAMT.insertCollisionAux_size
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T07:40:39.829065+00:00
-- url     : https://prove2.me/submissions/c8cc1910-a062-4c6d-b7d6-00c00a7d7e75

module
public import Definitions.hex_c8.hex_62.Def_VerifiedHAMT_Insert
public import Init.Data.Array.Basic
import all Init.Data.Array.Basic
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Definitions.hex_6c.hex_4a.Def_VerifiedHAMT_InsertSized

set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open Lean.PersistentHashMap
variable {α : Type u} {β : Type v}
namespace VerifiedHAMT
theorem _root_.solution [BEq α] (keys : Array α) (vals : Array β)
    (hsz : keys.size = vals.size) (i : Nat) (key : α) (value : β) :
    getCollisionNodeSize (insertCollisionAux ⟨.collision keys vals hsz, .mk ..⟩ i key value) =
      if (keys.drop i).contains key then keys.size else keys.size + 1 := by
  rw [insertCollisionAux.eq_def]
  dsimp only
  split
  · rename_i hi
    have step : (keys.drop i).contains key =
        ((key == keys[i]) || (keys.drop (i + 1)).contains key) := by
      have contains_drop (j : Nat) :
          (keys.drop j).contains key = (keys.toList.drop j).contains key := by
        simpa only [List.toArray_drop, Array.toArray_toList] using
          (List.contains_toArray (l := keys.toList.drop j) (a := key))
      simp only [contains_drop]
      have hs := congrArg (fun xs : List α => xs.contains key)
        (List.drop_eq_getElem_cons (l := keys.toList) (i := i) (by simpa using hi))
      simp only [List.contains_cons] at hs
      rw [Array.getElem_toList] at hs
      exact hs
    rw [step]
    split
    · simp_all [getCollisionNodeSize]
    · rename_i hk
      simpa [hk] using solution keys vals hsz (i + 1) key value
  · rename_i hi
    simp [getCollisionNodeSize, Array.extract_empty_of_size_le_start (by omega : keys.size ≤ i)]
termination_by keys.size - i
end VerifiedHAMT
