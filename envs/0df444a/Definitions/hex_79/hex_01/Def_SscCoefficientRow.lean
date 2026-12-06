-- Prove2me | Definitions.hex_79.hex_01.Def_SscCoefficientRow
-- name    : SscCoefficientRow
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:15.934974+00:00
-- url     : https://prove2.me/theorems/7901b5eb-a994-5ed6-9c68-ff82e7b451ec
-- title:
--   Correctness of one coefficient operation
-- statement:
--   Each step consumes exactly one field per operand, preserves the arithmetic settings and emits the specified scalar result.

import Definitions.hex_8f.hex_37.Def_SscCoefficientProgram
import Definitions.hex_a6.hex_27.Def_SscChunkFrame

namespace Ssc.D1.CoefficientProgram

open WordCode WordCode.Block WordRing

private theorem readEffect {v} (d : Field) (s : Store (v+32)) :
    let n := (s (localPort v 3)).length
    let x := s (localPort v (srcSlot d))
    (readField v d).proc.result s=Function.update (Function.update (Function.update
      (Function.update s (localPort v (srcSlot d)) (x.drop n)) (localPort v (dstSlot d)) (WordChunk.padded n x))
      (localPort v 11) []) (localPort v 12) [] :=
  WordChunk.effect ((chunkMap d).trans (localPort v)) s

@[local simp] private theorem localLocal {v} (s : Store (v+32)) (i j : Fin 32) (w : List Bool) :
    Function.update s (localPort v i) w (localPort v j)=if j=i then w else s (localPort v j) := by
  by_cases h : j=i <;> simp_all [Function.update_apply]
@[local simp] private theorem localInternal {v} (s : Store (v+32)) (i : Fin 32) (j : Fin v) (w : List Bool) :
    Function.update s (localPort v i) w (internal v j)=s (internal v j) := Function.update_of_ne (separate _ _) _ _
@[local simp] private theorem internalLocal {v} (s : Store (v+32)) (i : Fin v) (j : Fin 32) (w : List Bool) :
    Function.update s (internal v i) w (localPort v j)=s (localPort v j) := Function.update_of_ne (separate' _ _) _ _
@[local simp] private theorem internalInternal {v} (s : Store (v+32)) (i j : Fin v) (w : List Bool) :
    Function.update s (internal v i) w (internal v j)=if j=i then w else s (internal v j) := by
  by_cases h : j=i <;> simp_all [Function.update_apply]

structure Loaded {v} (K : Kernel v) (s t : Store (v+32)) : Prop where
  left : t (internal v K.left)=WordChunk.padded (s (localPort v 3)).length (s (localPort v 6))
  right : t (internal v K.right)=WordChunk.padded (s (localPort v 3)).length (s (localPort v 7))
  leftRest : t (localPort v 6)=(s (localPort v 6)).drop (s (localPort v 3)).length
  rightRest : t (localPort v 7)=(s (localPort v 7)).drop (s (localPort v 3)).length
  out : t (localPort v 2)=s (localPort v 2)
  width : t (localPort v 3)=s (localPort v 3)
  params : Agrees K.settings (t ∘ internal v) (s ∘ internal v)

theorem loadSpec {v} (K : Kernel v) (s : Store (v+32)) : Loaded K s ((load K).proc.result s) := by
  constructor
  all_goals try
    (solve | simp (disch := decide) [load,series,seq,skip,assign,readEffect,srcSlot,dstSlot,K.separate,K.separate.symm])
  intro j hj
  have a : j≠K.left := fun e=>K.leftFree (e ▸ hj)
  have b : j≠K.right := fun e=>K.rightFree (e ▸ hj)
  simp (disch := decide) [Function.comp_def,load,series,seq,skip,assign,readEffect,srcSlot,dstSlot,a,b]

theorem extractSpec {v} (K : Kernel v) (s : Store (v+32)) :
    (extract K).proc.result s (localPort v 8)=WordChunk.padded (s (localPort v 3)).length (s (internal v K.output)) := by
  simp (disch := decide) [extract,seq,assign,readEffect,srcSlot,dstSlot]

theorem harvestSettings {v} (K : Kernel v) (op : Op) (j : Fin v) (inside : j∈K.settings) :
    internal v j∉(harvest K op).writes := by
  have l : j≠K.left := fun e=>K.leftFree (e ▸ inside)
  have r : j≠K.right := fun e=>K.rightFree (e ▸ inside)
  have ok : internal v j∉(Allocation.place (internal v) (K.code op)).writes := by
    change internal v j∉(K.code op).writes.map (internal v)
    simpa using K.settingsSafe op j inside
  simp [harvest,invoke,load,extract,seq,series,skip,assign,readWrites,ok,l,r]

structure RowResult {v A} (K : Kernel v) (params : Store v) (encode : A→List Bool) (result : A)
    (s t : Store (v+32)) (leftTail rightTail : List Bool) : Prop where
  left : t (localPort v 6)=leftTail
  right : t (localPort v 7)=rightTail
  output : t (localPort v 2)=s (localPort v 2)++encode result
  width : t (localPort v 3)=s (localPort v 3)
  settings : Agrees K.settings (t ∘ internal v) params

theorem row {v A} (K : Kernel v) (op : Op) (params : Store v) (algebra : RingCode A)
    (enc : A→List Bool) (valid : Implements K params algebra enc) (n : ℕ) (fixed : ∀ a,(enc a).length=n)
    (a b : A) (leftTail rightTail : List Bool) (s : Store (v+32))
    (parameters : Agrees K.settings (s ∘ internal v) params) (w : (s (localPort v 3)).length=n)
    (left : s (localPort v 6)=enc a++leftTail) (right : s (localPort v 7)=enc b++rightTail) :
    RowResult K params enc (act algebra op a b) s ((round K op).proc.result s) leftTail rightTail := by
  let t := (load K).proc.result s
  have load_ : Loaded K s t := loadSpec K s
  let u := (invoke K op).proc.result s
  have before (x : A) (tail : List Bool) : WordChunk.padded n (enc x++tail)=enc x :=
    fixed x ▸ WordChunk.readPrefix (enc x) tail
  have left_ : t (internal v K.left)=enc a := by rw [load_.left,w,left,before]
  have right_ : t (internal v K.right)=enc b := by rw [load_.right,w,right,before]
  have args_ : Agrees K.settings (t ∘ internal v) params := fun j hj => (load_.params j hj).trans (parameters j hj)
  have ans := valid op a b (t ∘ internal v) args_ left_ right_
  have value : u (internal v K.output)=enc (act algebra op a b) :=
    (Allocation.atPort (internal v) t ((K.code op).proc.result (t ∘ internal v)) K.output).trans ans
  have localEq (j : Fin 32) : u (localPort v j)=t (localPort v j) :=
    (Allocation.place (internal v) (K.code op)).frame _ (externalSafe _ j) t
  let z := (extract K).proc.result u
  have finalVal : z (localPort v 8)=enc (act algebra op a b) := by
    rw [show z (localPort v 8)=_ from extractSpec K u,localEq 3,load_.width,w,value]
    simpa using before (act algebra op a b) []
  have localSame (j : Fin 32) (a : j≠13) (b : j≠8) (c : j≠11) (d : j≠12) :
      z (localPort v j)=t (localPort v j) := by
    have safe : localPort v j∉(extract K).writes := by simp [extract,seq,assign,readWrites,srcSlot,dstSlot,a,b,c,d]
    exact ((extract K).frame _ safe u).trans (localEq j)
  have unchanged (j : Fin 32) (ne_ : j≠2) : (round K op).proc.result s (localPort v j)=z (localPort v j) :=
    (append (localPort v 2) (localPort v 8)).frame _ (by simp [append,ne_]) z
  constructor
  · rw [unchanged 6 (by decide),localSame 6 (by decide) (by decide) (by decide) (by decide),load_.leftRest,left,w,←fixed a]
    simp
  · rw [unchanged 7 (by decide),localSame 7 (by decide) (by decide) (by decide) (by decide),load_.rightRest,right,w,←fixed b]
    simp
  · change Function.update z (localPort v 2) (z (localPort v 2)++z (localPort v 8)) (localPort v 2)=_
    rw [Function.update_self]
    rw [localSame 2 (by decide) (by decide) (by decide) (by decide),load_.out,finalVal]
  · rw [unchanged 3 (by decide),localSame 3 (by decide) (by decide) (by decide) (by decide),load_.width]
  · intro j hj
    have safe : internal v j∉(round K op).writes := by simp [round,seq,append,harvestSettings K op j hj]
    exact ((round K op).frame _ safe s).trans (parameters j hj)

end Ssc.D1.CoefficientProgram


