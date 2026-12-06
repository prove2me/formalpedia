-- Prove2me | Definitions.hex_e4.hex_b9.Def_SscPointwiseRun
-- name    : SscPointwiseRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:19.04775+00:00
-- url     : https://prove2.me/theorems/e4b952b7-96c0-5b1b-bb2e-004f7a7b836b
-- title:
--   Correctness of arithmetic on packed vectors
-- statement:
--   For fixed-width encoded elements, the finite program returns the packed vector of all coordinatewise operation results.

import Definitions.hex_cf.hex_8f.Def_SscPointwise

namespace Ssc.D1.Pointwise
open WordCode WordCode.Block WordRing CoefficientProgram

@[local simp] private theorem update {v} (s : Store (v+32)) (i j : Fin 32) (w : List Bool) :
    Function.update s (localPort v i) w (localPort v j)=if j=i then w else s (localPort v j) := by
  by_cases h : j=i <;> simp_all [Function.update_apply]

private theorem getOfFn {A m} (f : Fin m→A) (i : Fin m) : (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=_; simp

theorem implements {v A m w} (K : Kernel v) (params : Store (v+32)) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K (params ∘ internal v) ops enc) (fixed : ∀ a,(enc a).length=w)
    (width : (params (localPort v 3)).length=w) (size : (params (localPort v 4)).length=m) :
    Implements (kernel K) params (algebra ops m) (words enc) := by
  intro op x y s config lhs rhs
  change s (localPort v 0)=_ at lhs
  change s (localPort v 1)=_ at rhs
  have localEq (i : Fin 32) (h : i=3 ∨ i=4) : s (localPort v i)=params (localPort v i) :=
    config _ (by change _∈configuration K; rcases h with rfl|rfl <;> simp [configuration])
  have childEq (i : Fin v) (h : i∈K.settings) : s (internal v i)=params (internal v i) :=
    config _ (by change _∈configuration K; simp [configuration,h])
  let t := (header v).proc.result s
  have hleft : t (localPort v 6)=words enc x := by simp (disch := decide) [t,header,series,seq,skip,clear,assign,lhs]
  have hright : t (localPort v 7)=words enc y := by simp (disch := decide) [t,header,series,seq,skip,clear,assign,rhs]
  have empty : t (localPort v 2)=[] := by simp (disch := decide) [t,header,series,seq,skip,clear,assign]
  have cnt : t (localPort v 10)=s (localPort v 4) := by simp (disch := decide) [t,header,series,seq,skip,clear,assign]
  have width' : t (localPort v 3)=s (localPort v 3) := (header v).frame _ (by
    simp (disch := decide) [header,series,seq,skip,assign,clear]) s
  have child : Agrees K.settings (t ∘ internal v) (params ∘ internal v) := fun i hi =>
    ((header v).frame (internal v i) (by simp [header,series,seq,skip,assign,clear]) s).trans (childEq i hi)
  let ps := (List.finRange m).map (fun i=>(x.get i,y.get i))
  have f := many K op (params ∘ internal v) ops enc valid w fixed ps [] [] t (s (localPort v 4)) child
    (by rw [width',localEq 3 (Or.inl rfl),width]) cnt
    (by simp [ps,localEq 4 (Or.inr rfl),size])
    (by simpa only [ps,List.flatMap_map,Function.comp_def,List.append_nil,wordList] using hleft)
    (by simpa only [ps,List.flatMap_map,Function.comp_def,List.append_nil,wordList] using hright)
  let res := arrayOp (act ops op) x y
  have field : (fields K op).proc.result s (localPort v 2)=words enc res := by
    change (mapFields K op).proc.result t (localPort v 2)=_
    rw [f.output,empty,List.nil_append]
    simp [ps,wordList,res,arrayOp,getOfFn,List.flatMap_map,Function.comp_def]
  have keep : (fields K op).proc.result s (localPort v 0)=s (localPort v 0) :=
    (fields K op).frame _ (localSafe K op 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) s
  have clipped := LocalOutput.output (ports v) (fields K op) s
  change (code K op).proc.result s (localPort v 14)=
    WordChunk.padded ((fields K op).proc.result s (localPort v 0)).length ((fields K op).proc.result s (localPort v 2)) at clipped
  rw [keep,lhs,field,length enc fixed] at clipped
  have coeflen := length enc fixed res
  have full : WordChunk.padded (m*w) (words enc res)=words enc res := by
    rw [←coeflen]; simpa using WordChunk.readPrefix (words enc res) []
  rw [full] at clipped
  change (code K op).proc.result s (localPort v 14)=_
  cases op <;> exact clipped

end Ssc.D1.Pointwise


