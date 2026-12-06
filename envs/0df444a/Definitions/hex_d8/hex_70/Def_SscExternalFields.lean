-- Prove2me | Definitions.hex_d8.hex_70.Def_SscExternalFields
-- name    : SscExternalFields
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:56.68315+00:00
-- url     : https://prove2.me/theorems/d87078af-0afe-5195-9a0d-f0aa8a195761
-- title:
--   Input dimension reader
-- statement:
--   Two finite programs read one unary field from the original input alphabet and locate the succeeding field.

import Definitions.hex_6b.hex_e7.Def_SscWordProcedureOps
import Definitions.hex_a3.hex_49.Def_SscUnaryResources

namespace Ssc.D1.ExternalFields

open WordCode WordCode.WordProcedure WordCode.Resources

/-- A unary field in the two-bit representation of the external TM alphabet. -/
def lanes : UnaryReader.Slots 3 := ⟨0,1,2,by decide,by decide,by decide⟩
def reader : Block 3 := Block.unary 0 1 2

def fields (raw : List Bool) := reader.proc.result ![raw,[],[]]
def number (raw : List Bool) := fields raw 1
def rest (raw : List Bool) := fields raw 0

theorem independent (s : Store 3) : reader.proc.result s=fields (s 0) := by
  let t : Store 3 := ![s 0,[],[]]
  have initialized : (UnaryReader.init lanes).result s=(UnaryReader.init lanes).result t := by
    funext j
    fin_cases j <;> simp (disch := decide) [UnaryReader.init,lanes,t,Proc.seq_result,Function.update_of_ne]
  change (UnaryReader.loop lanes).result ((UnaryReader.init lanes).result s)=(UnaryReader.loop lanes).result ((UnaryReader.init lanes).result t)
  rw [initialized]

def valueOp : Operation 3 1 where
  input := Fin.castAddEmb 2
  output := 1
  body := reader
  eval s := number (s 0)
  polynomial := unary_poly _ _ _ (by decide) (by decide) (by decide)
  correct s := congrFun (independent s) 1

def restOp : Operation 3 1 where
  input := Fin.castAddEmb 2
  output := 0
  body := reader
  eval s := rest (s 0)
  polynomial := unary_poly _ _ _ (by decide) (by decide) (by decide)
  correct s := congrFun (independent s) 0

theorem split (n : ℕ) (tail : List Bool) :
    number (UnaryReader.encoded n tail)=List.replicate n true ∧ rest (UnaryReader.encoded n tail)=tail := by
  let s : Store 3 := ![UnaryReader.encoded n tail,[],[]]
  have read_ := (UnaryReader.read lanes s n tail rfl).1
  change (UnaryReader.program lanes).result s 1=_ ∧ (UnaryReader.program lanes).result s 0=_
  rw [read_]; simp (disch := decide) [UnaryReader.frame,lanes,Function.update_of_ne]

end Ssc.D1.ExternalFields


