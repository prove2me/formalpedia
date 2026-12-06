-- Prove2me | Definitions.hex_0b.hex_23.Def_SscWordLimit
-- name    : SscWordLimit
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:56.776302+00:00
-- url     : https://prove2.me/theorems/0b23fa6b-cf01-5914-804d-74bea26bf9f6
-- title:
--   Bounded register loops
-- statement:
--   A caller-supplied word bounds every live register of a counted loop. The limiting operation preserves each valid iteration.

import Definitions.hex_6b.hex_e7.Def_SscWordProcedureOps

namespace Ssc.WordCode.WordLimit

open WordProcedure Resources

def prefixCode : WordProcedure.Command 4 5 := sequence [
  call (binary BinaryWord.drop) 2 ![0,1],call (binary BinaryWord.drop) 3 ![0,2],call (binary BinaryWord.take) 2 ![0,3]]

private theorem trimmed (x w : List Bool) :
    WordChunk.padded ((x.drop (x.drop w.length).length).length) x=x.take w.length := by
  have h := WordChunk.readPrefix (x.take w.length) (x.drop w.length)
  rw [List.take_append_drop] at h
  convert h using 2
  simp only [List.length_drop,List.length_take]; omega

def takePrefix : Operation 9 2 := operation prefixCode (Fin.castAddEmb 2) 2 (fun s=>(s 0).take (s 1).length) (by
  intro s
  change WordChunk.padded (((s 0).drop ((s 0).drop (s 1).length).length).length) (s 0)=(s 0).take (s 1).length
  exact trimmed ..)

def clamp {v w} (size : 9≤w) (cap : Fin v) : List (Fin v)→WordProcedure.Command v w
  | [] => idle
  | j::js => (call (takePrefix.place (Fin.castLEEmb size)) j ![j,cap]).thenDo (clamp size cap js)

theorem clampEval {v w} (size : 9≤w) (cap : Fin v) (ls : List (Fin v)) (s : Store v) (j : Fin v) :
    (clamp size cap ls).eval s j=if j∈ls then (s j).take (s cap).length else s j := by
  induction ls generalizing s with
  | nil => simp [clamp]
  | cons i ls ih =>
    let a := Function.update s i ((s i).take (s cap).length)
    change (clamp size cap ls).eval a j=_
    have budget : a cap=s cap := by
      by_cases eq : cap=i
      · subst i; simp [a]
      · exact Function.update_of_ne eq ..
    rw [ih,budget]
    by_cases eq : j=i
    · subst j
      simp [a,List.take_take]
    · have same : a j=s j := Function.update_of_ne eq ..
      simp [same,eq]

def clipped {v w} (size : 9≤w) (cap counter : Fin v) (c : WordProcedure.Command v w) :=
  c.thenDo (clamp size cap ((List.finRange v).filter (fun j=>j≠counter)))

theorem clippedEval {v w} (size : 9≤w) (cap counter : Fin v) (c : WordProcedure.Command v w) (s : Store v) (j : Fin v) :
    (clipped size cap counter c).eval s j=if j=counter then c.eval s j else (c.eval s j).take (c.eval s cap).length := by
  rw [clipped,then_eval,clampEval]; by_cases eq : j=counter <;> simp [eq]

theorem clippedFits {v w} (size : 9≤w) (cap counter : Fin v) (c : WordProcedure.Command v w)
    (keep : ∀s,c.eval s counter=s counter) (same : ∀s,c.eval s cap=s cap) (B : ℕ) (s : Store v) (fit : Fits s B) :
    Fits ((clipped size cap counter c).eval s) B := by
  intro j; rw [clippedEval]; split
  · subst j; rw [keep]; exact fit _
  · rw [same,List.length_take]; exact (min_le_left ..).trans (fit _)

theorem within {v w} (size : 9≤w) (cap counter : Fin v) (c : WordProcedure.Command v w) (s : Store v)
    (fit : Fits (c.eval s) (c.eval s cap).length) : (clipped size cap counter c).eval s=c.eval s := by
  funext j; rw [clippedEval]; split
  · rfl
  · exact List.take_of_length_le (fit _)

/-- Bound private work and exposed register lengths by a caller-supplied word.
On an iteration within its proved space envelope the command has its original result. -/
def loop {v w} (size : 9≤w) (cap counter : Fin v) (c : WordProcedure.Command v w)
    (keep : ∀s,c.eval s counter=s counter) (same : ∀s,c.eval s cap=s cap) : WordProcedure.Command v w :=
  counted counter (clipped size cap counter c) (fun s=>by rw [clippedEval,if_pos rfl,keep]) 0
    (fun B s _ fit=>clippedFits size cap counter c keep same B s fit)

end Ssc.WordCode.WordLimit


