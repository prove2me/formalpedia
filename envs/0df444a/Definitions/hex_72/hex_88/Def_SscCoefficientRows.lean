-- Prove2me | Definitions.hex_72.hex_88.Def_SscCoefficientRows
-- name    : SscCoefficientRows
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:39.592625+00:00
-- url     : https://prove2.me/theorems/72881c1e-f16a-5e09-8c0f-664ff100e119
-- title:
--   Correctness of streaming coefficient sequences
-- statement:
--   The fixed finite program returns all pointwise results in order and preserves the suffixes of both inputs.

import Definitions.hex_79.hex_01.Def_SscCoefficientRow

namespace Ssc.D1.CoefficientProgram

open WordCode WordCode.Block WordRing

structure ManyResult {v} (K : Kernel v) (params : Store v) (s t : Store (v+32))
    (leftTail rightTail out : List Bool) : Prop where
  left : t (localPort v 6)=leftTail
  right : t (localPort v 7)=rightTail
  output : t (localPort v 2)=s (localPort v 2)++out
  width : t (localPort v 3)=s (localPort v 3)
  settings : Agrees K.settings (t ∘ internal v) params

/-- The finite loop streams two coefficient sequences from the input registers.
Both suffixes can already contain unrelated records. -/
theorem many {v A} (K : Kernel v) (op : Op) (params : Store v) (algebra : RingCode A)
    (enc : A→List Bool) (valid : Implements K params algebra enc) (n : ℕ) (fixed : ∀ a,(enc a).length=n)
    (pairs : List (A×A)) (leftTail rightTail : List Bool) (s : Store (v+32)) (counter : List Bool)
    (parameters : Agrees K.settings (s ∘ internal v) params) (w : (s (localPort v 3)).length=n)
    (count : s (localPort v 10)=counter) (num : counter.length=pairs.length)
    (left : s (localPort v 6)=pairs.flatMap (fun x=>enc x.1)++leftTail)
    (right : s (localPort v 7)=pairs.flatMap (fun x=>enc x.2)++rightTail) :
    ManyResult K params s ((mapFields K op).proc.result s) leftTail rightTail
      (pairs.flatMap (fun x=>enc (act algebra op x.1 x.2))) := by
  let guard_ := (round K op).frame (localPort v 10) (roundSafe K op)
  induction pairs generalizing counter s with
  | nil =>
    have emp : counter=[] := List.length_eq_zero_iff.mp (by simpa using num)
    have h := Proc.repeat_empty _ _ guard_ s (count.trans emp)
    change (mapFields K op).proc.result s=s ∧ _ at h
    rw [h.1]
    exact ⟨by simpa using left,by simpa using right,by simp,rfl,parameters⟩
  | cons ab ps ih =>
    obtain ⟨a,b⟩ := ab
    cases counter with
    | nil => simp at num
    | cons h rest =>
      let start := Function.update s (localPort v 10) rest
      let next := (round K op).proc.result start
      have same (j : Fin 32) (ne_ : j≠10) : start (localPort v j)=s (localPort v j) :=
        Function.update_of_ne ((localPort v).injective.ne ne_) _ _
      have param : Agrees K.settings (start ∘ internal v) params := by
        intro j hj
        change Function.update s (localPort v 10) rest (internal v j)=params j
        rw [Function.update_of_ne (separate j 10)]
        exact parameters j hj
      let ls := ps.flatMap (fun x=>enc x.1)++leftTail
      let rs := ps.flatMap (fun x=>enc x.2)++rightTail
      have head_ := row K op params algebra enc valid n fixed a b ls rs start param
        ((congrArg List.length (same 3 (by decide))).trans w)
        ((same 6 (by decide)).trans (by simpa only [ls,List.flatMap_cons,List.append_assoc] using left))
        ((same 7 (by decide)).trans (by simpa only [rs,List.flatMap_cons,List.append_assoc] using right))
      have count' : next (localPort v 10)=rest := (guard_ start).trans (Function.update_self ..)
      have width' : next (localPort v 3)=s (localPort v 3) := head_.width.trans (same 3 (by decide))
      have tail_ := ih next rest head_.settings ((congrArg List.length width').trans w) count'
        (by simpa using num) head_.left head_.right
      have loop_ := Proc.repeat_step _ _ guard_ s h rest count
      change (mapFields K op).proc.result s=(mapFields K op).proc.result next ∧ _ at loop_
      rw [loop_.1]
      refine ⟨tail_.left,tail_.right,?_,tail_.width.trans width',tail_.settings⟩
      have out_ : next (localPort v 2)=s (localPort v 2)++enc (act algebra op a b) :=
        head_.output.trans (by rw [same 2 (by decide)])
      rw [tail_.output,out_]
      simp only [List.flatMap_cons,List.append_assoc]

end Ssc.D1.CoefficientProgram


