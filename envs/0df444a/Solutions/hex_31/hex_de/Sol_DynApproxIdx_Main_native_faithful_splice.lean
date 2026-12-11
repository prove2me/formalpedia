-- Prove2me | solution 1 for DynApproxIdx.Main.native_faithful_splice
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:13:56.509138+00:00
-- url     : https://prove2.me/submissions/ff8c8cb1-cfdb-44e3-917f-1557a46ec1f4

import Definitions.hex_a2.hex_80.Def_DynApproxIdx_Main_NativeFaithfulSplice
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
import Theorems.hex_89.hex_0d.Thm_DynApproxIdx_Main_native_faithful_by_entries

open DynApproxIdx.Main DynApproxIdx.Main.NativeFaithfulSplice
open DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)

def lastEntry (xs : List OrderedNameTable.Entry) : Measure := xs.getLast?.map (fun x=>digits x.1)

theorem listSplice (old replacement : Table) (i n : ℕ) (sound : Sound orderOps old) (rep : Sound orderOps replacement) :
    Sound orderOps (splice orderOps old i n replacement) ∧
    MeasuredSequence.flatten (splice orderOps old i n replacement)=
      (MeasuredSequence.flatten old).take i++MeasuredSequence.flatten replacement++((MeasuredSequence.flatten old).drop i).drop n := by
  apply (measured_sequence_splice _ _ orderOps lastEntry (by intro x;rfl) ?_).1 _ _ _ _ sound rep
  intro xs ys
  simp only [lastEntry,List.getLast?_append,orderOps]
  cases ys.getLast? <;> rfl

theorem solution : NativeFaithfulSplice.Spec := by
  intro op dec name orig new cut remove so sn fo fn
  rw [native_faithful_by_entries,(listSplice orig new cut remove so sn).2]
  intro e he
  simp only [List.mem_append] at he
  rcases he with (h|h)|h
  · exact fo e (List.mem_of_mem_take h)
  · exact fn e h
  · exact fo e (List.mem_of_mem_drop (List.mem_of_mem_drop h))
