-- Prove2me | solution 1 for BeyondDS.polyTimeComputable_tup_input_two
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:21:26.043005+00:00
-- url     : https://prove2.me/submissions/71dd7747-2d86-4289-9bcd-ee34e8dc627f

import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Theorems.hex_d3.hex_6c.Thm_Turing_SubsequentialTransducer_tm2_polytime
import Theorems.hex_2b.hex_08.Thm_Turing_TM2ComputableInPolyTime_tee
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime

open QAlgorithms.Complexity Turing
set_option autoImplicit false

namespace BeyondDS

private def encodeStep (_ : Unit) (bit : Bool) : Unit × Str := ((), [bit, bit])

private theorem run_encode (w : Str) :
    SubsequentialTransducer.run encodeStep (fun _ => [false, true]) () w = selfDelim w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change [b, b] ++ SubsequentialTransducer.run encodeStep (fun _ => [false, true]) () w = _
    rw [ih]
    rfl

/-- Doubling all data bits and appending the separator is a polynomial-time string map. -/
theorem polyTimeComputable_selfDelim : PolyTimeComputable selfDelim := by
  have he : SubsequentialTransducer.run encodeStep (fun _ => [false, true]) () = selfDelim :=
    funext run_encode
  rw [← he]
  exact SubsequentialTransducer.tm2_polytime _ _ _

private abbrev FirstState := Option (Option Bool)

/-- Before the first delimiter, read pairs and emit the bit from each repeated pair. -/
private def firstStep (state : FirstState) (bit : Bool) : FirstState × Str :=
  match state with
  | none => (none, [])
  | some none => (some (some bit), [])
  | some (some prev) =>
      if prev = bit then (some none, [bit])
      else if bit then (none, []) else (some none, [])

private def firstRun (s : FirstState) : Str → Str :=
  SubsequentialTransducer.run firstStep (fun _ => []) s

private theorem firstRun_done (rest : Str) : firstRun none rest = [] := by
  induction rest with
  | nil => rfl
  | cons b rest ih => exact ih

/-- Read the first self-delimiting field of a string and ignore the remaining fields. -/
def firstField : Str → Str := firstRun (some none)

theorem firstField_selfDelim (w rest : Str) : firstField (selfDelim w ++ rest) = w := by
  induction w with
  | nil => exact firstRun_done rest
  | cons b w ih =>
    change firstRun (some none) (b :: b :: (selfDelim w ++ rest)) = _
    simp only [firstRun, SubsequentialTransducer.run, firstStep, ite_true, List.nil_append,
      List.singleton_append]
    exact congrArg (b :: ·) ih

theorem polyTimeComputable_firstField : PolyTimeComputable firstField :=
  SubsequentialTransducer.tm2_polytime _ _ _

private def materializeOutput {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) f (id : Str → Str)) :
    TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) f where
  toTM2ComputableAux := M.toTM2ComputableAux
  time := M.time
  outputsFun := M.outputsFun

/-- The input and the two outputs of polynomial-time bit-string machines can be returned as
one self-delimiting tuple, in the same TM2 machine model. -/
theorem _root_.solution (f g : Str → Str)
    (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (fun w => tup [w, f w, g w]) := by
  obtain ⟨Pack⟩ := polyTimeComputable_selfDelim
  obtain ⟨First⟩ := polyTimeComputable_firstField
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  obtain ⟨ReadF⟩ := First.comp_of_polytime F
  obtain ⟨PackF⟩ := ReadF.comp_of_polytime Pack
  obtain ⟨TeeF⟩ := PackF.tee
  obtain ⟨ReadG⟩ := First.comp_of_polytime G
  obtain ⟨PackG⟩ := ReadG.comp_of_polytime Pack
  obtain ⟨TeeG⟩ := PackG.tee
  obtain ⟨Start⟩ := Pack.comp_of_polytime (materializeOutput TeeF)
  obtain ⟨Final⟩ := Start.comp_of_polytime (materializeOutput TeeG)
  have h (w : Str) :
      let p := selfDelim w ++ selfDelim (f (firstField (selfDelim w)))
      p ++ selfDelim (g (firstField p)) = tup [w, f w, g w] := by
    have hfirst : firstField (selfDelim w) = w := by
      simpa only [List.append_nil] using firstField_selfDelim w []
    dsimp only
    rw [hfirst, firstField_selfDelim]
    simp only [tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have hEq := funext h
  exact ⟨hEq ▸ Final⟩

#print axioms solution

end BeyondDS
